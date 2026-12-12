"""Least robust import cap with variable durations and separate efficiencies.

Usage: python -B dispatch.py losses.json --lean NewCertificate.lean
All inputs are exact decimals or quoted fractions. Output strings are exact
fractions. The optional Lean file proves the minimum for the supplied data.
"""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from fractions import Fraction as F
import json
from pathlib import Path
import re

from battery import Site


@dataclass(frozen=True)
class Plant(Site):
    hours: tuple[F, ...]
    eta_c: F
    eta_d: F

    def __post_init__(self):
        super().__post_init__()
        if len(self.hours) != len(self.demand) or min(self.hours) <= 0:
            raise ValueError("Supply one positive duration in hours per slot.")
        if not 0 < self.eta_c <= 1 or not 0 < self.eta_d <= 1:
            raise ValueError("Each efficiency must be in (0, 1].")

    @classmethod
    def load(cls, path):
        raw = json.loads(Path(path).read_text(encoding="utf8"), parse_float=F)
        unknown = set(raw) - {"capacity", "charge", "discharge", "initial", "demand",
                              "low", "high", "hours", "eta_charge", "eta_discharge"}
        if unknown:
            raise ValueError(f"Unknown fields: {sorted(unknown)}")
        d = tuple(map(F, raw["demand"]))
        return cls(*(F(raw[k]) for k in ("capacity", "charge", "discharge", "initial")),
                   d, tuple(map(F, raw.get("low", d))), tuple(map(F, raw.get("high", d))),
                   tuple(map(F, raw.get("hours", [1] * len(d)))),
                   F(raw.get("eta_charge", 1)), F(raw.get("eta_discharge", 1)))

    def fixed(self):
        return replace(self, lo=self.demand, hi=self.demand)

    def ideal(self):
        return replace(self, eta_c=F(1), eta_d=F(1))

    def draw(self, i, power):
        return self.hours[i] * power * (self.eta_c if power <= 0 else 1/self.eta_d)

    def power(self, i, draw):
        return draw / self.hours[i] * (1/self.eta_c if draw <= 0 else self.eta_d)


def intervals(s, cap):
    """Exact backward feasibility test with grid imports in [0,cap] kW."""
    if cap < 0:
        return None
    rows = [(s.x, s.x)]
    for i in reversed(range(len(s.demand))):
        if s.hi[i] - cap > s.D:
            return None
        l, u = rows[-1]
        l = max(F(), l + s.draw(i, max(-s.C, s.hi[i] - cap)))
        u = min(s.B, u + s.draw(i, min(s.D, s.lo[i])))
        if l > u:
            return None
        rows.append((l, u))
    return rows[::-1] if rows[-1][0] <= s.x <= rows[-1][1] else None


def command(s, plan, i, current, observed):
    """Causal action after seeing the current average load in kW."""
    if not s.lo[i] <= observed <= s.hi[i]:
        raise ValueError(f"Observed load outside bounds at slot {i}.")
    if not plan[i][0] <= current <= plan[i][1]:
        raise ValueError(f"Stored energy outside viable interval at boundary {i}.")
    y = max(plan[i+1][0], current - s.draw(i, min(s.D, observed)))
    return s.power(i, current - y), y


def simulate(s, cap, path):
    plan = intervals(s, cap)
    if plan is None:
        raise ValueError("No policy guarantees this cap.")
    if len(path) != len(s.hours):
        raise ValueError("Observed path length differs from the forecast horizon.")
    energy, grid, flows = [s.x], [], []
    for i, load in enumerate(path):
        p, y = command(s, plan, i, energy[-1], load)
        l, u = plan[i+1]
        if not (l <= y <= u and -s.C <= p <= s.D and 0 <= load-p <= cap
                and energy[-1]-y == s.draw(i, p)):
            raise ArithmeticError("Internal dispatch check failed.")
        grid.append(load-p)
        energy.append(y)
        flows.append(p)
    if energy[-1] != s.x:
        raise ArithmeticError("Terminal charge not restored.")
    losses = sum(p*h for p, h in zip(grid,s.hours)) - sum(d*h for d,h in zip(path,s.hours))
    return {"stored_kWh": energy, "grid_kW": grid, "battery_kW": flows, "loss_kWh": losses}


def minimum(s):
    """Exact affine lower cuts until the cap is achievable.

    Every nonterminal pass selects a strictly higher necessary cap from the
    finite set of valid lower lines. Storage.Efficient.minimum verifies both
    a final lower witness and the backward upper test for a specific input.
    """
    n = len(s.hi)
    peak, witness = F(), ("zero",)
    for i, h in enumerate(s.hi):
        if h - s.D > peak:
            peak, witness = h - s.D, ("inverter", i)
    while True:
        upper = s.x
        intercept, slope, end = s.x, F(), n
        modes = [None]*n
        next_peak, pick = peak, None
        for i in reversed(range(n)):
            upper = min(s.B, upper + s.draw(i, min(s.D, s.lo[i])))
            ceiling = upper if i else s.x
            v = s.hi[i] - peak
            if v <= -s.C:
                modes[i] = "recharge"
                intercept -= s.C * s.hours[i] * s.eta_c
            else:
                modes[i] = "charging" if v <= 0 else "delivering"
                k = s.hours[i] * (s.eta_c if v <= 0 else 1/s.eta_d)
                intercept += k*s.hi[i]
                slope += k
            if intercept - slope*peak <= 0:
                intercept, slope, end = F(), F(), i
            elif intercept - slope*peak > ceiling:
                if not slope:
                    raise ArithmeticError("Inconsistent constant lower bound.")
                threshold = (intercept - ceiling) / slope
                if threshold > next_peak:
                    next_peak, pick = threshold, (i, end)
        if pick is None:
            if intervals(s, peak) is None:
                raise ArithmeticError("Upper certificate failed.")
            return peak, witness
        i, end = pick
        witness = ("energy", i, end, tuple(modes[i:end]))
        peak = next_peak


def lean(s, peak, w, name="CheckedLoss"):
    if not re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("Choose a Lean module name using only letters, digits and underscores.")
    val = lambda f: f"({f})"
    seq = lambda a,b: "[" + ", ".join(f"s{i}" for i in range(a,b)) + "]"
    n = len(s.lo)
    namespace = "Storage.Checked.Power_" + name
    args = " ".join(map(val, [s.B, s.C, s.D, s.x]))
    out = ["import EfficiencyBound", "", "namespace " + namespace,
           "open Storage.Efficient", "noncomputable section", "",
           f"def eta : Efficiency := ⟨{val(s.eta_c)}, {val(s.eta_d)}, by norm_num, by norm_num, by norm_num, by norm_num⟩"]
    for i in range(n):
        out.append(f"def s{i} : Period := ⟨⟨{val(s.lo[i])}, {val(s.hi[i])}, by norm_num, 0, 0⟩, {val(s.hours[i])}, by norm_num⟩")
    defs = ", ".join(f"s{i}" for i in range(n))
    simp = "eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, " + defs
    out += [f"def slots : List Period := {seq(0,n)}", "",
            "set_option maxHeartbeats 8000000", "set_option maxRecDepth 16000", "",
            f"theorem least : IsLeast {{P : ℝ | 0 ≤ P ∧ Viable eta {args} (setCap P slots) {val(s.x)}}} {val(peak)} := by",
            "  refine minimum (by norm_num) ?_ ?_"]
    if w[0] == "zero":
        out += ["  · exact LowerBound.zero rfl"]
    elif w[0] == "inverter":
        i = w[1]
        out += [f"  · exact LowerBound.inverter {seq(0,i)} s{i} {seq(i+1,n)} rfl (by norm_num [s{i}])"]
    else:
        _, i, end, modes = w
        proof = "Line.terminal" if end == n else f"Line.stop {seq(end,n)}"
        for t in reversed(range(i,end)):
            proof = f"Line.{modes[t-i]} s{t} ({proof})"
        out += [f"  · refine LowerBound.energy {seq(0,i)} {seq(i,n)} _ _ rfl",
                f"      ({proof}) (by norm_num [eta, {defs}]) ?_",
                f"    norm_num [ceiling, {simp}]"]
    out += [f"  · norm_num [slots, setCap, Storage.Robust.Interval.contains, {simp}]",
            "", "end", "end " + namespace, "#print axioms " + namespace + ".least", ""]
    return "\n".join(out)


def advance_notice(s):
    """One power vector chosen before any load is observed. See AdvanceNotice.lean."""
    responsive = minimum(s)[0]
    widest = max(h-l for l,h in zip(s.lo,s.hi))
    peak = max(responsive,widest)
    planned = simulate(s,peak,s.lo)
    flows = planned["battery_kW"]
    for p,l,h in zip(flows,s.lo,s.hi):
        if not (0 <= l-p and h-p <= peak):
            raise ArithmeticError("Precommitted power vector violates a grid bound.")
    return {"least_cap_kW":peak,"widest_kW":widest,"battery_kW":flows,
            "stored_kWh":planned["stored_kWh"],"loss_kWh":planned["loss_kWh"]}


def report(s):
    result = {"committed_in_advance":advance_notice(s)}
    for label, model in (("known_ideal",s.fixed().ideal()),("robust_ideal",s.ideal()),
                         ("known_with_losses",s.fixed()),("robust_with_losses",s)):
        peak, witness = minimum(model)
        result[label] = {"least_cap_kW": peak, "lower_certificate": witness,
                         "viable_energy_kWh": intervals(model, peak),
                         "policy_on_nominal_load": simulate(model, peak, s.demand)}
    return result


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("file", type=Path)
    cli.add_argument("--lean", type=Path, help="Write a fresh Lean certificate for the robust cap.")
    opt = cli.parse_args()
    site = Plant.load(opt.file)
    print(json.dumps(report(site),default=str,indent=2))
    if opt.lean:
        if opt.lean.suffix != ".lean":
            cli.error("--lean must be a new .lean file")
        proof = lean(site, *minimum(site), opt.lean.stem)
        with opt.lean.open("x",encoding="utf8",newline="\n") as f:
            f.write(proof)


"""Exact peak caps for one lossless store, no exports, one-hour slots.

Usage: python -B battery.py day.json --lean DayCertificate.lean
Inputs are kWh of usable energy, kW of charge/discharge, and kWh of grid load.
The solver returns exact rational values. Optional output contains a Lean proof
of the least robust peak, validated separately with check_module.sh.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
import json
import re
from pathlib import Path


@dataclass(frozen=True)
class Site:
    B: F
    C: F
    D: F
    x: F
    demand: tuple[F, ...]
    lo: tuple[F, ...]
    hi: tuple[F, ...]

    def __post_init__(self):
        if not 0 <= self.x <= self.B or min(self.C, self.D) < 0:
            raise ValueError("Require 0 <= initial <= capacity and nonnegative equipment limits.")
        if not self.demand or not len(self.demand) == len(self.lo) == len(self.hi):
            raise ValueError("Demand and both bounds must cover the same nonempty horizon.")
        if not all(0 <= l <= d <= h for l, d, h in zip(self.lo, self.demand, self.hi)):
            raise ValueError("Each slot must satisfy 0 <= low <= demand <= high.")

    @classmethod
    def load(cls, path):
        raw = json.loads(Path(path).read_text(encoding="utf8"), parse_float=F)
        unknown = set(raw) - {"capacity", "charge", "discharge", "initial", "demand", "low", "high"}
        if unknown:
            raise ValueError(f"Unknown input fields: {sorted(unknown)}")
        d = tuple(map(F, raw["demand"]))
        return cls(*(F(raw[k]) for k in ("capacity", "charge", "discharge", "initial")),
                   d, tuple(map(F, raw.get("low", d))), tuple(map(F, raw.get("high", d))))

    def fixed(self):
        return Site(self.B, self.C, self.D, self.x, self.demand, self.demand, self.demand)


def sizing(s):
    mean = sum(s.demand, F()) / len(s.demand)
    flow = [v - mean for v in s.demand]
    swing = [F()]
    for v in flow:
        swing.append(swing[-1] + v)
    start, stop = max(swing), s.B + min(swing)
    rate = -min(flow) <= s.C and max(flow) <= s.D
    return {"level": mean, "capacity_needed": max(swing) - min(swing),
            "charge_needed": -min(flow), "discharge_needed": max(flow),
            "allowed_initial": [start, stop] if rate and start <= stop else None,
            "feasible_as_given": rate and start <= s.x <= stop}


def intervals(s, cap):
    """Exact backward test. Each row is an interval of viable boundary states."""
    after = [(s.x, s.x)]
    for low, high in reversed(list(zip(s.lo, s.hi))):
        l, u = after[-1]
        if cap < 0 or high - cap > s.D:
            return None
        l = max(F(), l + max(-s.C, high - cap))
        u = min(s.B, u + min(s.D, low))
        if u < l:
            return None
        after.append((l, u))
    return list(reversed(after)) if after[-1][0] <= s.x <= after[-1][1] else None


def run_policy(s, cap, observed):
    """Use only the observed current load and precomputed future intervals."""
    plan = intervals(s, cap)
    if plan is None:
        raise ValueError("No policy guarantees this cap.")
    if len(observed) != len(s.demand):
        raise ValueError("Observed loads must cover every slot.")
    x, grid = [s.x], []
    for i, d in enumerate(observed):
        if not s.lo[i] <= d <= s.hi[i]:
            raise ValueError(f"Observed load outside forecast in slot {i}.")
        l, u = plan[i + 1]
        y = max(l, x[-1] - min(s.D, d))
        flow = x[-1] - y
        if not (l <= y <= u and -s.C <= flow <= s.D and 0 <= d - flow <= cap):
            raise ArithmeticError("Inconsistent policy.")
        grid.append(d - flow)
        x.append(y)
    if x[-1] != s.x:
        raise ArithmeticError("Terminal charge mismatch.")
    return {"states": x, "imports": grid}


def minimum(s):
    """Exact threshold with a lower-bound witness, O(n²) time and O(n) storage.

    The required lower energy at each boundary is max_j(a[j] - j*cap).
    Keep only the largest intercept per slope. The upper energy U never
    depends on cap. Every inequality a[j] - j*cap <= U yields a necessary
    bound. At time zero U is replaced by the given starting charge.
    """
    n = len(s.hi)
    best, witness = F(), ("zero",)
    lines = [(s.x, n)]
    upper = s.x
    for i in reversed(range(n)):
        if s.hi[i] - s.D > best:
            best, witness = s.hi[i] - s.D, ("inverter", i)
        upper = min(s.B, upper + min(s.D, s.lo[i]))
        ceiling = s.x if i == 0 else upper
        new = [(a - s.C, end) for a, end in lines] + [(F(), i)]
        new[0] = max(new[0], (F(), i))
        for j, (a, end) in enumerate(lines, 1):
            new[j] = max(new[j], (a + s.hi[i], end))
        lines = new
        for j in range(1, len(lines)):
            a, end = lines[j]
            bound = F(a - ceiling) / j
            if bound > best:
                best, witness = bound, ("energy", i, end, j)
    if intervals(s, best) is None:
        raise ArithmeticError("Proposed cap failed the backward feasibility check.")
    return best, witness


def describe(s, witness):
    if witness[0] == "zero":
        return {"reason": "nonnegative imports"}
    if witness[0] == "inverter":
        return {"reason": "discharge limit", "slot": witness[1]}
    _, i, end, j = witness
    chosen = sorted(sorted(range(i, end), key=lambda k: -s.hi[k])[:j])
    return {"reason": "energy available", "begin": i, "end_exclusive": end,
            "peak_slots": chosen, "other_slots": "recharge at most the charging limit"}


def lean(s, peak, w, name="CheckedLoad"):
    """Produce a concrete, checkable proof. The solver is outside Lean's trusted base."""
    val = lambda f: f"({f})"
    seq = lambda a, b: "[" + ", ".join(f"s{i}" for i in range(a, b)) + "]"
    n = len(s.lo)
    if not re.fullmatch("[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("Use a Lean file name beginning with a letter and no spaces or punctuation.")
    namespace = f"Storage.Checked.Case_{name}"
    args = " ".join(map(val, [s.B, s.C, s.D, s.x]))
    out = ["import PeakBound", "", "namespace " + namespace, "open Storage.Robust", "",
           "noncomputable section"]
    out += [f"private def s{i} : Slot := ⟨{val(l)}, {val(h)}, by norm_num, 0, 0⟩"
            for i, (l, h) in enumerate(zip(s.lo, s.hi))]
    defs = ", ".join(f"s{i}" for i in range(n))
    out += [f"private def slots : List Slot := {seq(0,n)}", "",
            "set_option maxHeartbeats 4000000", "set_option maxRecDepth 16000", "",
            f"theorem least : IsLeast {{P : ℝ | 0 ≤ P ∧ Viable {args} (setCap P slots) {val(s.x)}}} {val(peak)} := by",
            "  refine minimum (by norm_num) ?_ ?_"]
    if w[0] == "zero":
        out += ["  · exact LowerBound.zero rfl"]
    elif w[0] == "inverter":
        i = w[1]
        out += [f"  · exact LowerBound.inverter {seq(0,i)} s{i} {seq(i+1,n)} rfl (by norm_num [s{i}])"]
    else:
        _, i, end, j = w
        chosen = set(describe(s, w)["peak_slots"])
        proof = "Line.terminal" if end == n else f"Line.stop {seq(end,n)}"
        for t in reversed(range(i, end)):
            op = "demand" if t in chosen else "recharge"
            proof = f"Line.{op} s{t} ({proof})"
        out += [f"  · refine LowerBound.energy {seq(0,i)} {seq(i,n)} _ _ rfl",
                f"      ({proof}) (by decide) ?_",
                f"    norm_num [ceiling, plan, back, min_def, max_def, {defs}]"]
    out += [f"  · norm_num [slots, setCap, plan, back, Interval.contains, min_def, max_def, {defs}]",
            "", "end", "end " + namespace, "#print axioms " + namespace + ".least", ""]
    return "\n".join(out)


def report(s):
    ans = {"flat_nominal": sizing(s)}
    for key, model in (("known_load", s.fixed()), ("uncertain_load", s)):
        peak, witness = minimum(model)
        ans[key] = {"least_cap": peak, "lower_bound": describe(model, witness),
                    "viable_start_intervals": intervals(model, peak),
                    "policy_on_nominal_path": run_policy(model, peak, s.demand)}
    return ans


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("file", type=Path)
    cli.add_argument("--lean", type=Path, help="Create a new Lean proof of the least robust cap.")
    opt = cli.parse_args()
    site = Site.load(opt.file)
    print(json.dumps(report(site), default=str, indent=2))
    if opt.lean:
        if opt.lean.suffix != ".lean":
            cli.error("--lean must be a new .lean file")
        proof = lean(site, *minimum(site), opt.lean.stem)
        with opt.lean.open("x", encoding="utf8", newline="\n") as f:
            f.write(proof)


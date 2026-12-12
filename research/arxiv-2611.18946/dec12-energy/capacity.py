"""Choose usable storage and starting energy for a fixed grid import limit.

Run python -B capacity.py losses.json 8. The grid limit is in kW.
The model and input format are the same as dispatch.py.
"""
from argparse import ArgumentParser
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import json

from dispatch import Plant, intervals, simulate


def design(s, cap):
    """One backward pass. Capacity and starting charge are decision variables."""
    cap = F(cap)
    if cap < 0:
        raise ValueError("Grid import limit must be nonnegative.")
    zero = F()
    need = spend = prefix = reserve = room = swing = zero
    witnesses = {"swing":None, "start":0, "room":None}
    for i in reversed(range(len(s.hi))):
        if s.hi[i] - cap > s.D:
            return dict(possible=False, reason="discharge_limit", slot=i+1,
                        required_discharge_kW=s.hi[i]-cap)
        a = s.draw(i, max(-s.C, s.hi[i]-cap))
        b = s.draw(i, min(s.D, s.lo[i]))
        prefix = max(zero, prefix+a)
        need += a
        spend += b
        if need > spend:
            return dict(possible=False, reason="incompatible_end_charge", slot=i+1,
                        conflicting_kWh=need-spend)
        if prefix-spend > reserve:
            reserve = prefix-spend
            witnesses["start"] = i
        if need > room:
            room = need
            witnesses["room"] = i
        if prefix > swing:
            swing = prefix
            witnesses["swing"] = i
    if need > 0:
        return dict(possible=False, reason="net_energy_deficit",
                    deficit_kWh=need)
    if prefix >= reserve:
        witnesses["start"] = 0
    start = max(reserve,prefix)
    capacity = max(swing,start+room)
    sized = replace(s, B=capacity, x=start)
    if intervals(sized,cap) is None:
        raise ArithmeticError("Capacity recommendation failed viability check.")
    if capacity > s.B:
        current = None
    else:
        current = [start,s.B-room]
    return dict(possible=True, least_capacity_kWh=capacity, minimum_start_kWh=start,
                minimum_headroom_kWh=room, maximum_swing_kWh=swing,
                boundary_witness=witnesses,
                start_at_least_capacity_kWh=[start,capacity-room],
                start_at_current_capacity_kWh=current,
                works_as_configured=bool(current and start <= s.x <= current[1]),
                example_dispatch=simulate(sized,cap,s.demand))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("file",type=Path)
    cli.add_argument("limit",type=F)
    args = cli.parse_args()
    print(json.dumps(design(Plant.load(args.file),args.limit),default=str,indent=2))

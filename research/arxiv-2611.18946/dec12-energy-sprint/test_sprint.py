"""Replay checks for delayed recharge, lower bounds and robustness."""
from fractions import Fraction as Q
from dataclasses import replace
from random import Random
import csv
from reserve_start import HERE,use_spare,days,minimum
from replay import site
from refill import refill
from sizing import B,D,run


def test():
    table=lambda path:{r["date"]:r for r in csv.DictReader(path.read_text().splitlines())}
    original=table(HERE.parent/"dec12-meter"/"rolling.csv")
    slow=table(HERE/"reserve.csv")
    fast=table(HERE/"refill.csv")
    assert original.keys()==slow.keys()==fast.keys() and len(original)==256
    for day,r in original.items():
        assert slow[day]["half_peak"]==r["spare_kW"]
        assert slow[day]["half_target"]==r["limit_kW"]
        for policy in ("half","reserve","retarget"):
            assert slow[day][policy+"_target"]==fast[day][policy+"_target"]
            if not int(slow[day][policy+"_miss_slots"]):
                assert not int(fast[day][policy+"_miss_slots"])
    # Extra stored energy does not guarantee better results with slow recharge.
    forecast=tuple(map(Q,[0,0,3,0]))
    s=site(forecast,capacity=Q(2),rate=Q(4),length=Q(1))
    s=replace(s,lo=(Q(0),)*4,eta_c=Q(1),eta_d=Q(1))
    full=replace(s,x=s.B)
    goal,_=minimum(s)
    loads=tuple(map(Q,[3,0,0,2]))
    assert goal==2
    assert use_spare(s,goal,loads)[0]==[2,1,0,2]
    assert use_spare(full,goal,loads)[0]==[2,0,0,3]
    assert max(refill(full,goal,loads)[0])==2
    rng=Random(1626)
    for _ in range(400):
        n=rng.randrange(1,20)
        forecast=tuple(Q(rng.randrange(160)) for _ in range(n))
        s=replace(site(forecast),lo=(Q(0),)*n,x=Q(rng.randrange(31)))
        cap,_=minimum(s)
        actual=tuple(Q(rng.randrange(200)) for _ in range(n))
        refill(s,cap,actual)
    data=dict(days())
    for date,energy,power in [("2017-06-22",B-Q(1,10**6),D),
                              ("2017-06-15",B,D-Q(1,10**6))]:
        try:
            run(data[date],energy,power)
        except ArithmeticError:
            continue
        raise AssertionError("Undersized equipment passed")
    print("Baseline and cap comparisons, 400 random paths, counterexample and undersizing checks passed.")


if __name__=="__main__":
    test()

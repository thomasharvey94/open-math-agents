"""First time-variation allowance that makes a threshold possible.

Use the original survey only. Ages are absolute offsets in hours from
one reference time. The rate allowance is in signal units per hour.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse

from field_checks import load, read
from transect import Witness, rational


def critical(record):
    base = load(dict(record,drift=0))
    q,h = base.route,base.height
    age = (Q(0),)+tuple(map(rational,record["survey"].get("hours",[0]*len(q.indices))))
    candidates = {Q(0)}
    for i in q.indices:
        if age[i]:
            for reach in (q.d[0][i],q.length+q.d[i][0]):
                candidates.add((h-q.cap[i]-q.rate*reach)/age[i])
        for j in range(i+1,len(q.cap)):
            if age[i]+age[j]:
                candidates.add((2*h-q.cap[i]-q.cap[j]-q.rate*q.d[i][j])/(age[i]+age[j]))
    choices = sorted(t for t in candidates if t>=0)

    def possible(t):
        p=load(dict(record,drift=t))
        return isinstance(p.route.decide(h,p.faults),Witness)

    lo,hi=-1,len(choices)
    while lo+1<hi:
        mid=(lo+hi)//2
        if possible(choices[mid]):
            hi=mid
        else:
            lo=mid
    return choices[hi] if hi<len(choices) else None


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("survey",type=Path)
    r=read(parser.parse_args().survey)
    p=load(r)
    t=critical(r)
    print("Highest compatible signal at the chosen rate",p.route.maximum(p.faults).peak)
    if t is None:
        print("The threshold is impossible at every finite temporal rate.")
    else:
        print("The threshold is possible exactly for rate allowances at or above",t)

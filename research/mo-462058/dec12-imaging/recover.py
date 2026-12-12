"""Exact inversion of even-walk totals to reflection-orbit counts.

Each input integer is the sum of the full histogram's readings with multiplicity,
beginning with length zero. A return to the origin counts both endpoints.
The algorithm retains all possibilities in the requested radius and reports
the longest common prefix. It never chooses one orientation of a single pixel.
"""
import argparse
from functools import lru_cache
import json
from math import comb
from pathlib import Path
from random import Random
from readout import parse_image, histogram
from shell_search import solutions


def paths(n, i, j):
    """Walk count at length n+2j from (0,0) to (i,n-i).

    Transform (x,y) into (x+y,x-y), count unrestricted walks, and reflect
    paths at their first forbidden x or y. The subtracted images are at
    displacement (i+2,n-i) or (i,n-i+2) from their reflected starts.
    """
    t = n + 2*j
    def choose(a):
        return comb(t,a) if 0 <= a <= t else 0
    return ((choose(j)+choose(j-2))*choose(j+i)
            - choose(j-1)*(choose(j+i-1)+choose(j+i+1)))


@lru_cache(maxsize=3000)
def contribution(n, i, stop):
    # A distinguished visit partitions a return into two independent paths.
    ways = [paths(n,i,j) for j in range(stop-n+1)]
    return [sum(ways[k]*ways[j-k] for k in range(j+1)) for j in range(len(ways))]


def deposit(values, n, digits):
    updated = values.copy()
    for i, d in enumerate(digits):
        if d:
            for j, x in enumerate(contribution(n,i,len(values)-1)):
                updated[n+j] += d*x
    return updated


def fold(points, stop):
    result = [[0]*(n//2+1) for n in range(stop+1)]
    for x,y in set(points):
        if x+y <= stop:
            result[x+y][min(x,y)] += 1
    return list(map(tuple,result))


def simulate(points, stop):
    values = [0]*(stop+1)
    for n,digits in enumerate(fold(points,stop)):
        values = deposit(values,n,digits)
    return values


def recover(values):
    if not isinstance(values,list) or not 1<=len(values)<=220 or any(
            type(x) is not int or x<0 for x in values):
        raise ValueError("Supply a JSON array of 1 to 220 nonnegative integers.")
    branches = [([], [0]*len(values))]
    widths=[]
    for n, value in enumerate(values):
        following=[]
        for prefix, baseline in branches:
            target=value-baseline[n]
            if target<0:
                continue
            # Only nonnegative orbit counts are admissible here.
            for data in solutions(n,target)[0]:
                if min(data)<0:
                    continue
                updated=deposit(baseline,n,data)
                if updated[n]!=value:
                    raise ArithmeticError("Path formula and shell equation disagree")
                following.append((prefix+[data],updated))
        branches=following
        widths.append(len(branches))
        if not branches:
            raise ValueError(f"No binary image can give these exact totals through length {2*n}.")
    if any(replay!=values for _,replay in branches):
        raise ArithmeticError("Forward reconstruction failed")
    profiles=[row for row,_ in branches]
    known=next((n-1 for n,s in enumerate(zip(*profiles)) if len(set(s))>1),len(values)-1)
    return dict(last_length=2*(len(values)-1), determined_radius=known,
                candidate_counts=widths, profiles=profiles)


def check():
    # Independent recurrence for paths from the corner on the quarter-plane.
    ways={(0,0):1}
    for length in range(65):
        following={}
        for (x,y),cnt in ways.items():
            assert cnt==paths(x+y,x,(length-x-y)//2)
            for u,v in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                if min(u,v)>=0:
                    following[u,v]=following.get((u,v),0)+cnt
        ways=following
    rng=Random(462058)
    for stop in [0,1,3,7,10,13,14,15,28,33,34,62,63]:
        for _ in range(4):
            img={(i,n-i) for n in range(stop+1) for i in range(n+1) if rng.random()<0.33}
            totals=simulate(img,stop)
            known=recover(totals)
            assert fold(img,stop) in known['profiles']
            if stop not in (14,33,62):
                assert known['determined_radius']==stop
            if stop<=14:
                for i,v in enumerate(totals):
                    assert v==sum(k*m for k,m in histogram(img,i).items())
    a,b={(6,8)},{(4,10),(5,9),(9,5)}
    x,y=simulate(a,15),simulate(b,15)
    assert x[:-1]==y[:-1] and y[-1]-x[-1]==45753708
    assert recover(x[:-1])['determined_radius']==13
    assert recover(x)['profiles']==[fold(a,15)]
    assert recover(y)['profiles']==[fold(b,15)]
    try:
        recover([2])
    except ValueError:
        pass
    else:
        raise ArithmeticError("Accepted impossible corner sum")
    print("Path counts, direct histograms, 52 inversions and the length-28 collision passed.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--image",type=parse_image,help='Generate totals from a JSON list of marked pixels.')
    mode.add_argument("--totals",type=Path,help="Read the exact integer totals from a JSON file.")
    mode.add_argument("--check",action="store_true")
    parser.add_argument("--radius",type=int,default=15,help="Maximum half-length to simulate.")
    opts=parser.parse_args()
    try:
        if opts.check:
            check()
        elif opts.image is not None:
            if not 0<=opts.radius<=219:
                parser.error("Choose a radius in [0,219].")
            print(json.dumps(simulate(opts.image,opts.radius)))
        else:
            print(json.dumps(recover(json.loads(opts.totals.read_text(encoding="utf-8-sig"))),indent=2))
    except (OSError,ValueError,RuntimeError) as error:
        parser.error(str(error))

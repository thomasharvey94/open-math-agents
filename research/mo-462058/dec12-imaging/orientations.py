"""Enumerate complete binary images compatible with the first two raw moments.

The image is returned only to the requested radius, up to simultaneous exchange
of the axes. Unobserved pixels outside the last half-length are unconstrained.
A search limit aborts the calculation without declaring a unique result.
"""
import argparse
import json
from functools import lru_cache
from itertools import combinations, product

from pathlib import Path
from random import Random
from readout import parse_image, histogram, example
from recover import recover


def measure(points, stop):
    """Exact first and second sums over all even returns through length 2*stop."""
    points=set(points)
    v=int((0,0) in points)
    layer={(0,0): (1,v,v)}
    totals=[v]
    squares=[v]
    for step in range(1,2*stop+1):
        nxt={}
        for (x,y),(count,first,second) in layer.items():
            for p in ((x+1,y),(x,y+1),(x-1,y),(x,y-1)):
                if min(p)<0 or sum(p)>2*stop-step:
                    continue
                old,v,w=nxt.get(p,(0,0,0))
                if p in points:
                    v+=count
                    w+=2*first+count
                nxt[p]=(old+count,v+first,w+second)
        layer=nxt
        if step%2==0:
            _,v,w=layer[0,0]
            totals.append(v)
            squares.append(w)
    return {"totals":totals,"squares":squares}


def swap(p):
    return p[1],p[0]


def canonical(points):
    return min(tuple(sorted(points)),tuple(sorted(map(swap,points))))


@lru_cache(maxsize=5000)
def interaction(u,v,stop):
    """Loss in squared readings for opposite orientations of u and v."""
    if max(u[0],v[0])+max(u[1],v[1])>stop:
        return (0,)*(stop+1)
    a=measure([u,v],stop)["squares"]
    b=measure([u,swap(v)],stop)["squares"]
    diff=tuple(x-y for x,y in zip(a,b))
    if min(diff)<0 or not any(diff):
        raise ArithmeticError("Pair coefficient contradicts polarization")
    return diff


def split(profile):
    shared,singles=set(),[]
    for n,digits in enumerate(profile):
        for i,d in enumerate(digits):
            u=(n-i,i)
            if d==2 or (d==1 and i==n-i):
                shared.update([u,swap(u)])
            elif d:
                singles.append(u)
    return shared,singles


def candidates(profile, squares, budget):
    base,singles=split(profile)
    stop=len(profile)-1
    maximum=measure(base|set(singles),stop)["squares"]
    target=tuple(a-b for a,b in zip(maximum,squares))
    width=len(singles)
    edges={(i,j):interaction(u,singles[j],stop)
           for i,u in enumerate(singles) for j in range(i)}
    weights=[tuple(sum(v[k] for (i,j),v in edges.items() if i>=idx) for k in range(stop+1))
             for idx in range(width+1)]

    def visit(signs,needed):
        budget[0]-=1
        if budget[0]<0:
            raise RuntimeError("Search limit reached. Reduce the observation prefix or increase --limit.")
        i=len(signs)
        if not all(0<=x<=y for x,y in zip(needed,weights[i])):
            return
        if i==width:
            yield base|{swap(u) if flip else u for u,flip in zip(singles,signs)}
            return
        # A simultaneous reflection has no effect on the data.
        for flip in ((False,True) if i else (False,)):
            remaining=list(needed)
            for j,prior in enumerate(signs):
                if flip!=prior:
                    for k,x in enumerate(edges[i,j]):
                        remaining[k]-=x
            yield from visit(signs+[flip],remaining)
    yield from visit([],target)


def solve(data,radius=None,limit=100000):
    if not isinstance(data,dict) or set(data)!={"totals","squares"}:
        raise ValueError("Expected an object with totals and squares.")
    a,b=data["totals"],data["squares"]
    if not isinstance(a,list) or not isinstance(b,list) or len(a)!=len(b) or not 1<=len(a)<=17:
        raise ValueError("Supply two equal-length arrays from length zero through at most 32 steps.")
    if not all(type(x) is int and x>=0 for x in a+b):
        raise ValueError("All moments must be nonnegative integers.")
    stop=len(a)-1
    if radius is None:
        radius=stop
    if not 0<=radius<=stop:
        raise ValueError("Radius must lie between zero and the last measured half-length.")
    profiles=recover(a)["profiles"]
    masks=set()
    count=0
    budget=[limit]
    for profile in profiles:
        for roots in candidates(profile,b,budget):
            if measure(roots,stop)!=data:
                raise ArithmeticError("Forward verification failed")
            count+=1
            masks.add(canonical({v for v in roots if sum(v)<=radius}))
    if not count:
        raise ValueError("No binary image agrees with these exact moments.")
    return dict(radius=radius, last_length=2*stop, folded_candidates=len(profiles),
                full_prefix_candidates=count, searched_nodes=limit-budget[0],
                unique_up_to_reflection=len(masks)==1, images=sorted(masks))


def check():
    # Compare against the entire 10-pixel triangle.
    cells=[(x,n-x) for n in range(4) for x in range(n+1)]
    groups={}
    for bits in product([False,True],repeat=len(cells)):
        points={p for p,b in zip(cells,bits) if b}
        data=measure(points,3)
        key=tuple(data["totals"]),tuple(data["squares"])
        groups.setdefault(key,set()).add(canonical(points))
    for (a,b),expected in groups.items():
        result=solve(dict(totals=list(a),squares=list(b)))
        assert set(result["images"])==expected
    rng=Random(462058)
    for _ in range(24):
        points={(x,n-x) for n in range(8) for x in range(n+1) if rng.randrange(4)==0}
        data=measure(points,7)
        for n in range(8):
            obs=histogram(points,n)
            assert data["totals"][n]==sum(x*v for x,v in obs.items())
            assert data["squares"][n]==sum(x*x*v for x,v in obs.items())
        assert canonical(points) in solve(data)["images"]
    for r in range(3,12):
        a,b,n=example(r)
        short=solve(measure(a,n-1),r)
        assert set(short["images"])=={canonical(a),canonical(b)}
        long=solve(measure(a,n),r)
        assert long["images"]==[canonical(a)]
    print("1,024 exhaustive masks,",len(groups),"data groups, 24 random masks and 9 sharp pairs passed.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--image",type=parse_image)
    modes.add_argument("--input",type=Path)
    modes.add_argument("--check",action="store_true")
    parser.add_argument("--through",type=int,default=20,help="Last even length to simulate.")
    parser.add_argument("--radius",type=int,help="Only list candidates within this distance.")
    parser.add_argument("--limit",type=int,default=100000,help="Maximum search nodes.")
    args=parser.parse_args()
    try:
        if args.check:
            check()
        elif args.image is not None:
            if args.through%2 or not 0<=args.through<=32:
                parser.error("Choose an even length from zero to 32.")
            print(json.dumps(measure(args.image,args.through//2)))
        else:
            data=json.loads(args.input.read_text(encoding="utf-8-sig"))
            print(json.dumps(solve(data,args.radius,args.limit),indent=2))
    except (ValueError,OSError,RuntimeError) as err:
        parser.error(str(err))

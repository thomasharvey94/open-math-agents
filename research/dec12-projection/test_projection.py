"""Independent exhaustive enumeration, robust decoding and threshold tests."""
from itertools import combinations
import json
from pathlib import Path
from random import Random
from projection import collision, decode, design, signature


def independent_family():
    # Enumerate supports without constructing row candidates.
    out=[]
    for indices in combinations(range(16),8):
        pixels=set(indices)
        if all(sum(4*y+x in pixels for x in range(4))==2 for y in range(4)) and all(
            sum(4*y+x in pixels for y in range(4))==2 for x in range(4)):
            out.append(["".join("1" if 4*y+x in pixels else "0" for x in range(4)) for y in range(4)])
    return sorted(out)


def independent_projection(m,v):
    # Visit one detector line at a time and test every grid point.
    a,b=v
    origin=min(0,3*b)
    result=[]
    for t in range(origin,3*a+max(0,3*b)+1):
        value=0
        for y in range(4):
            for x in range(4):
                if a*x+b*y==t:
                    value+=int(m[y][x])
        result.append(value*4)
    return result


def validate():
    expected=json.loads(Path(__file__).with_name("projection.json").read_text())
    d=design()
    assert d==expected
    family=independent_family()
    assert family==d["masks"] and len(family)==90
    direct=[[independent_projection(m,v) for v in d["views"]] for m in family]
    assert direct==d["readings"] and all(sum(v)==32 for r in direct for v in r)
    ranges=[]
    delta=0
    for v in direct[0]:
        ranges.append(((1<<len(v))-1)<<delta)
        delta+=len(v)
    # Build a comparison bitset across all 54 bins for each unordered pair.
    flat=[sum(r,[]) for r in direct]
    comparisons=[sum((x!=y)<<i for i,(x,y) in enumerate(zip(u,v)))
                 for u,v in combinations(flat,2)]
    assert len(comparisons)==4005 and delta==54
    rng=Random(3275)
    decoded=0
    for idx,plan in enumerate(d["plans"]):
        selected=[i for i in range(6) if idx & (1<<i)]
        assert plan["id"]==idx and plan["views"]==selected
        mask=sum(ranges[i] for i in selected)
        assert mask.bit_count()==plan["bins"]
        dist=min((r&mask).bit_count() for r in comparisons)
        assert dist==plan["distance"]
        e=plan["errors"]
        assert 2*e<dist<=2*(e+1)
        a,b=plan["pair"]
        u,v=[signature(direct[i],selected) for i in [a,b]]
        assert sum(x!=y for x,y in zip(u,v))==dist and a!=b
        obs=collision(u,v)
        assert {a,b}<=set(decode(d,selected,obs,e+1))
        if e>=0:
            for i,r in enumerate(direct):
                obs=[x+rng.choice([-1,1]) for x in signature(r,selected)]
                for f in rng.sample(range(len(obs)),e):
                    obs[f]=rng.choice([-1000,1000])
                assert decode(d,selected,obs,e)==[i]
                decoded+=1
    best=[max(p["distance"] for p in d["plans"] if len(p["views"])==k) for k in range(7)]
    assert best==[0,0,6,10,14,18,22]
    assert [min(p["bins"] for p in d["plans"] if p["errors"]>=e) for e in range(11)]==[
        17,17,17,27,27,34,37,44,44,54,54]
    print("All 90 masks, 540 projections, 4,005 pairs, 64 view plans and",
          decoded,"decoding trials passed.")


if __name__=="__main__":
    validate()

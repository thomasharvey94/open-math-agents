"""Optimize a six-terminal network with ten identical links and one link of distinct reliability."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial

import numpy as np

N = 6
PAIRS = list(combinations(range(N), 2))
INDEX = {e:i for i,e in enumerate(PAIRS)}
PERMS = [[INDEX[tuple(sorted((p[u],p[v])))] for u,v in PAIRS] for p in permutations(range(N))]


def supports():
    seen = set()
    for k in range(1,11):
        for support in combinations(range(15),k):
            mask = sum(1<<i for i in support)
            if mask not in seen:
                orbit = {sum(1<<p[i] for i in support) for p in PERMS}
                seen.update(orbit)
                yield support, len(orbit)


def partitions(prefix=(0,)):
    if len(prefix) == N:
        yield prefix
    else:
        for x in range(max(prefix)+2):
            yield from partitions(prefix+(x,))


def compositions(k):
    for cuts in combinations(range(1,10),k-1):
        marks=(0,*cuts,10)
        yield [b-a for a,b in zip(marks,marks[1:])]


def calculate(ps):
    blocks=list(partitions())
    assert len(blocks)==203
    cross=np.array([[int(pi[u]!=pi[v]) for u,v in PAIRS] for pi in blocks],dtype=np.int64)
    mu=np.array([(-1)**max(pi)*factorial(max(pi)) for pi in blocks],dtype=np.int64)
    tables = []
    for p in ps:
        a,b=p.numerator,p.denominator
        powers=np.array([(b-a)**k*b**(10-k) for k in range(11)],dtype=np.int64)
        # Bound all signed sums and intermediate products before using machine integers.
        assert sum(abs(int(x)) for x in mu)*b**10 < (1<<63)-1
        tables.append(powers)
    best=[{} for _ in ps]
    count=0
    for support, size in supports():
        multiplicities=np.array(list(compositions(len(support))),dtype=np.int64)
        count+=len(multiplicities)*size
        crossing_counts=multiplicities@cross[:,list(support)].T
        for p_index,powers in enumerate(tables):
            terms=powers[crossing_counts]*mu
            intercept=terms.sum(axis=1)
            slopes=-terms@cross
            assert min(intercept)>=0 and slopes.min()>=0
            for idx,(a,row) in enumerate(zip(intercept,slopes)):
                a=int(a)
                for edge,d in enumerate(row):
                    d=int(d)
                    if d not in best[p_index] or a>best[p_index][d][0]:
                        ordinary=tuple((PAIRS[i],int(v)) for i,v in zip(support,multiplicities[idx]))
                        best[p_index][d]=(a,ordinary,PAIRS[edge])
    assert count == comb(24,10)
    return best,count


def upper_hull(records):
    hull=[]
    for d,(a,ordinary,edge) in sorted(records.items()):
        while hull:
            d0,a0,start,*_=hull[-1]
            cut=F(a0-a,d-d0)
            if start is None or start<cut:
                break
            hull.pop()
        start=cut if hull else None
        hull.append((d,a,start,ordinary,edge))
    active=[]
    for i,(d,a,start,ordinary,edge) in enumerate(hull):
        lower=max(F(0),start) if start is not None else F(0)
        upper=min(F(1),hull[i+1][2]) if i+1<len(hull) else F(1)
        if lower<upper:
            # Linearity certifies the entire interval from these two endpoint tests.
            for x in (lower,upper):
                assert all(a+x*d>=other[0]+x*slope for slope,other in records.items())
            active.append((lower,upper,a,d,ordinary,edge))
    return active


def direct(ordinary,edge,p):
    edges=[e for e,n in ordinary for _ in range(n)]
    assert len(edges)==10
    a,b=p.numerator,p.denominator
    base=slope=0
    for mask in range(1<<10):
        labels=list(range(N))
        def join(u,v):
            l,r=labels[u],labels[v]
            labels[:]=[l if i==r else i for i in labels]
        for i,e in enumerate(edges):
            if mask>>i&1:
                join(*e)
        before=len(set(labels))==1
        join(*edge)
        after=len(set(labels))==1
        k=mask.bit_count()
        weight=a**k*(b-a)**(10-k)
        base+=weight*before
        slope+=weight*(int(after)-int(before))
    return base,slope


if __name__=='__main__':
    from pathlib import Path
    import json
    ps=[F(1,4),F(1,2),F(9,10)]
    results,count=calculate(ps)
    output={}
    print(count,"labeled ordinary multigraphs;",count*15,"marked designs per baseline")
    for p,records in zip(ps,results):
        intervals=[]
        for l,u,a,d,ordinary,e in upper_hull(records):
            assert (a,d)==direct(ordinary,e,p)
            intervals.append(dict(lower=str(l),upper=str(u),constant=a,slope=d,
                                  denominator=p.denominator**10,ordinary=ordinary,special=e))
            print(p,l,u,"R(q)=(",a,"+",d,"q)/",p.denominator**10)
        output[str(p)]=intervals
    Path(__file__).with_name("envelopes.json").write_text(json.dumps(output,indent=2)+"\n")

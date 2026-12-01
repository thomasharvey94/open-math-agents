"""Verify heptagon families directly from integral vertices and the enumerated upper bound."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def between(a,p,b):
    return all(min(l,h)<=v<=max(l,h) for l,v,h in zip(a,p,b))
def meet(a,b,c,d):
    x,y,z,w=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    return (x*y<0 and z*w<0 or x==0 and between(a,c,b) or y==0 and between(a,d,b)
            or z==0 and between(c,a,d) or w==0 and between(c,b,d))
@cache
def triangulations(i,j):
    if j==i+1:return [()]
    return [left+right+((i,k,j),) for k in range(i+1,j)
            for left in triangulations(i,k) for right in triangulations(k,j)]
def transforms(n,ts):
    index={frozenset(t):i for i,t in enumerate(ts)}
    return [[index[frozenset(tuple(sorted((k+s*x)%n for x in q)) for q in t)]
             for t in ts] for s in (1,-1) for k in range(n)]
def orbit(mask,actions):
    return {sum(1<<v for i,v in enumerate(a) if mask>>i&1) for a in actions}
def check(n,witness,upper):
    tr=triangulations(0,n-1)
    actions=transforms(n,tr)
    expected=set(map(int,upper.read_text().split()))
    seen=set()
    has_flat=0
    for line in witness.read_text().splitlines():
        m,*v=map(int,line.split())
        p=list(zip(v[::2],v[1::2]))
        assert len(set(p))==len(p)==n
        assert sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(p,p[1:]+p[:1]))>0
        for i in range(n):
            a,b,c=p[i-1],p[i],p[(i+1)%n]
            assert orient(a,b,c)!=0 or (between(a,b,c) and a!=b!=c)
            for j in range(i+2,n):
                if (j+1)%n!=i:assert not meet(b,c,p[j],p[(j+1)%n])
        pos={q for q in combinations(range(n),3) if orient(*(p[i] for i in q))>0}
        assert sum(1<<i for i,t in enumerate(tr) if all(q in pos for q in t))==m
        assert m not in seen
        seen.add(m)
        has_flat+=any(orient(*q)==0 for q in combinations(p,3))
    assert seen==expected
    reps={min(orbit(m,actions)) for m in seen}
    print(len(seen),'labelled families,',len(reps),'dihedral classes;',has_flat,'witnesses with collinear triples')
    print('orbits by size',dict(sorted(Counter(len(orbit(m,actions)) for m in reps).items())))
    return reps
if __name__=='__main__':
    f=sys.argv[1] if len(sys.argv)>1 else 'generic-7.txt'
    check(7,root/f,root/'upper-7.txt')


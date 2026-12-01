"""Reconstruct each orbit of realized legal-diagonal graphs using only integer arithmetic."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import importlib.util
import sys

root=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("verify_seven",root/"verify-seven.py")
V=importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
def check(n,witness,upper,partial=False):
    t=V.triangulations(0,n-1)
    diag=[(a,b) for a,b in combinations(range(n),2) if 1<b-a<n-1]
    dg=[sum(1<<i for i,d in enumerate(diag) if any(set(d)<=set(f) for f in q)) for q in t]
    perms=[[diag.index(tuple(sorted(((k+s*a)%n,(k+s*b)%n)))) for a,b in diag]
           for s in [1,-1] for k in range(n)]
    want={int(x) for x in upper.read_text().split()}
    seen=set(); by_orbit=Counter(); by_size=Counter(); maximum_grid=0
    for line in witness.read_text().splitlines():
        values=list(map(int,line.split()))
        assert len(values)==1+2*n
        g,*coords=values
        p=list(zip(coords[::2],coords[1::2]))
        assert len(set(p))==n
        assert sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(p,p[1:]+p[:1]))>0
        signed={q:V.orient(*(p[i] for i in q)) for q in combinations(range(n),3)}
        assert all(signed.values())
        for i in range(n):
            for j in range(i+2,n):
                if (j+1)%n!=i:assert not V.meet(p[i],p[(i+1)%n],p[j],p[(j+1)%n])
        legal=[all(signed[q]>0 for q in T) for T in t]
        union=0
        for ok,mask in zip(legal,dg):
            if ok:union|=mask
        assert union==g
        assert all(ok==(mask&g==mask) for ok,mask in zip(legal,dg))
        orbit=V.orbit(g,perms)
        assert not seen&orbit
        seen.update(orbit)
        by_orbit[len(orbit)]+=1
        by_size[sum(legal)]+=len(orbit)
        maximum_grid=max(maximum_grid,*(max(v)-min(v) for v in zip(*p)))
    assert seen<=want
    print(len(want),'possible,',len(seen),'witnessed in',sum(by_orbit.values()),'dihedral classes; maximum integer coordinate span',maximum_grid)
    print('orbit sizes',dict(sorted(by_orbit.items())))
    print('families by triangulation count',dict(sorted(by_size.items())))
    if seen!=want:print('missing orbit reps',sorted({min(V.orbit(g,perms)) for g in want-seen}))
    if not partial:assert seen==want
    return seen
if __name__=='__main__':
    check(8,root/'graphs-witnesses-8.txt',root/'graphs-upper-8.txt','--partial' in sys.argv)


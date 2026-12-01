"""Exact classification candidates and integral witnesses for labelled hexagons."""
from itertools import combinations, permutations
from functools import cache
from pathlib import Path
import json
n=6
triples=list(combinations(range(n),3))
diags=[(i,j) for i,j in combinations(range(n),2) if 1<j-i<n-1]
@cache
def tris(i,j):
    if j<=i+1:return [()]
    return [A+B+((i,k,j),) for k in range(i+1,j) for A in tris(i,k) for B in tris(k,j)]
T=tris(0,n-1)
td=[sum(1<<i for i,d in enumerate(diags) if any(set(d)<=set(tr) for tr in t)) for t in T]
tt=[sum(1<<triples.index(v) for v in t) for t in T]
def induced(mask): return sum(1<<i for i,v in enumerate(td) if v&mask==v)
def family(signs): return sum(1<<i for i,v in enumerate(tt) if v&signs==v)
def connected(F):
    if not F:return False
    seen=F&-F
    while True:
        nxt=seen
        for i,l in enumerate(td):
            if not (seen>>i)&1:continue
            for j,r in enumerate(td):
                if (F>>j)&1 and (l^r).bit_count()==2:nxt|=1<<j
        if nxt==seen:return seen==F
        seen=nxt
candidates=sorted({induced(i) for i in range(1<<len(diags)) if connected(induced(i))})
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def valid(p):
    def meet(a,b,c,d):
        if max(min(a[0],b[0]),min(c[0],d[0]))>min(max(a[0],b[0]),max(c[0],d[0])):return False
        if max(min(a[1],b[1]),min(c[1],d[1]))>min(max(a[1],b[1]),max(c[1],d[1])):return False
        return orient(a,b,c)*orient(a,b,d)<=0 and orient(c,d,a)*orient(c,d,b)<=0
    for i in range(n):
        a,b,c=p[i-1],p[i],p[(i+1)%n]
        if orient(a,b,c)==0 and sum((a[k]-b[k])*(c[k]-b[k]) for k in (0,1))>=0:return False
        for j in range(i+2,n):
            if (j+1)%n==i:continue
            if meet(b,c,p[j],p[(j+1)%n]):return False
    return True
def witness(p):
    if not valid(p):return 0
    return family(sum(1<<k for k,(a,b,c) in enumerate(triples) if orient(p[a],p[b],p[c])>0))
def actions(p):
    for k in range(n):
        q=p[k:]+p[:k]
        yield q
        yield tuple((-x,y) for x,y in q[::-1])
def orbit(F):
    out=set()
    for s in (1,-1):
        for k in range(n):
            mask=0
            for i,t in enumerate(T):
                if (F>>i)&1:
                    u={tuple(sorted(((k+s*x)%n for x in a))) for a in t}
                    mask|=1<<next(j for j,v in enumerate(T) if set(v)==u)
            out.add(mask)
    return out
def search():
    from random import Random
    rng=Random(93)
    pts=list((i,j) for i in range(7) for j in range(7))
    found={}
    for _ in range(100000):
        p=tuple(rng.sample(pts,n)); F=witness(p)
        if F and F not in found:
            for q in actions(p): found[witness(q)]=q
    return found
if __name__=="__main__":
    found=search()
    missing=set(candidates)-set(found)
    bad=set(found)-set(candidates)
    print("candidates",len(candidates),"witnesses",len(found),"noncandidates",bad)
    for x in sorted(missing):
        if x==min(orbit(x)):print(x,len(orbit(x)),[i for i in range(14) if x>>i&1])
    Path(__file__).with_name("hex-witnesses.json").write_text(json.dumps(found))


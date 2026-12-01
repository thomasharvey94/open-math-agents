"""Exact axis-aligned rectangle embeddings and five-tile covers on a cubical grid."""
from functools import cache
from itertools import permutations, product
from pathlib import Path
from math import isqrt
import sys,json

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
X,Y,Z=(1,0,0),(0,1,0),(0,0,1)

def catalogue(m,L,W):
    coords=range(1-m,m,2)
    cells=sorted({tuple(v[p] for p in order) for t in coords for u in coords for s in [-m,m]
                  for v in [(s,t,u)] for order in permutations(range(3))})
    index={v:i for i,v in enumerate(cells)}
    assert len(cells)==6*m*m
    orientations=[]
    for pm in permutations(range(3)):
        parity=(-1)**sum(pm[i]>pm[j] for i in range(3) for j in range(i+1,3))
        for signs in product([-1,1],repeat=3):
            if signs[0]*signs[1]*signs[2]*parity==1:orientations.append((pm,signs))
    symmetry=[[index[tuple(s*c[p] for p,s in zip(pm,signs))] for c in cells] for pm,signs in orientations]
    @cache
    def step(frame,axis):
        c,n,a,b=frame
        d=(a,b)[axis];inward=neg(n)
        nc=add(add(c,d),d)
        if max(map(abs,nc))<=m:return nc,n,a,b
        return add(add(c,d),inward),d,(inward if axis==0 else a),(inward if axis==1 else b)
    def patch(x,y):
        previous=[]; out=[]
        frame=((x,y,m),Z,X,Y)
        for j in range(W):
            row=[]
            for i in range(L):
                u=frame if i==0 else step(row[-1],0)
                if j and step(previous[i],1)!=u:return
                row.append(u)
                out.append(index[u[0]])
            frame=step(frame,1); previous=row
        if len(set(out))==len(out):return out
    masks=set();base=set()
    for x in coords:
        for y in coords:
            pts=patch(x,y)
            if pts:
                orbit=[sum(1<<f[v] for v in pts) for f in symmetry]
                masks.update(orbit);base.add(min(orbit))
    return cells,masks,base

def cover(cells,masks,base,count):
    full=(1<<len(cells))-1
    hits=[[] for _ in cells]
    for a in masks:
        v=a
        while v:
            bit=v&-v;hits[bit.bit_length()-1].append(a);v^=bit
    tried=0
    def recurse(rem,depth):
        nonlocal tried
        tried+=1
        if depth==1:return [rem] if rem in masks else None
        v=rem; best=None
        while v:
            b=v&-v;v^=b
            choices=[a for a in hits[b.bit_length()-1] if a&rem==a]
            if not choices:return
            if best is None or len(choices)<len(best):
                best=choices
                if len(best)==1:break
        for a in best:
            result=recurse(rem^a,depth-1)
            if result is not None:return [a]+result
    for a in sorted(base):
        result=recurse(full^a,count-1)
        if result:return tried,[a]+result
    return tried,None
if __name__=='__main__':
    m=int(sys.argv[1]);count=5
    assert 6*m*m%count==0
    area=6*m*m//count
    for W in range(1,isqrt(area)+1):
        if area%W:continue
        L=area//W
        cells,masks,base=catalogue(m,L,W)
        tried,sol=cover(cells,masks,base,count)
        print(m,L,W,len(masks),tried,bool(sol),flush=True)
        if sol:
            Path(__file__).with_name(f'cover-{m}-{L}-{W}.json').write_text(json.dumps([[cells[i] for i in range(len(cells)) if a>>i&1] for a in sol]))


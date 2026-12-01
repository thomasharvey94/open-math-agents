"""Enumerate necessary orientation signs of six planar points with distinct abscissas."""
from itertools import combinations,permutations,product
from functools import cache
from pathlib import Path
import json
import hex as H
T=H.triples
def sign(x):return (x>0)-(x<0)
def permitted(q):
    if all(s==0 for s in q):return True
    if q.count(0)>1:return False
    # A zero is possible only at the transition from positive to negative or vice versa.
    return all(a>=b for a,b in zip(q,q[1:])) or all(a<=b for a,b in zip(q,q[1:]))
rules={tuple(T.index(t) for t in combinations(q,3)) for q in combinations(range(6),4)}
patterns=tuple(x for x in product((-1,0,1),repeat=4) if permitted(x))
def signs():
    def visit(v):
        if len(v)==len(T):
            yield tuple(v)
            return
        for x in (-1,0,1):
            w=v+[x]
            if all(any(all(p[j]==w[i] for j,i in enumerate(q) if i<len(w)) for p in patterns)
                   for q in rules if len(v) in q):
                yield from visit(w)
    yield from visit([])
def idx(a,b,c):
    t=(a,b,c)
    return T.index(tuple(sorted(t))),(-1)**sum(t[i]>t[j] for i,j in combinations(range(3),2))
def all_families():
    found=set()
    count=0
    for s in signs():
        count+=1
        d={(i,j,k):s[m]*a for (i,j,k),(m,a) in lookups}
        for ring,invalid,turns,bits in tests:
            if any(d[a]*d[b]<0 and d[c]*d[e]<0 for a,b,c,e in invalid): continue
            if any(d[a]==0 for a in turns):continue
            t=H.family(sum(1<<i for i,a in enumerate(bits) if d[a]>0))
            if t:found.add(t)
    print(count,'orientation tables;',len(found),'families before rotations')
    return set().union(*(H.orbit(f) for f in found))
lookups=[(q,idx(*q)) for q in permutations(range(6),3)]
tests=[]
for tail in permutations(range(1,6)):
    ring=(0,)+tail
    invalid=[]
    turns=[]
    for i in range(6):
        a,b=ring[i],ring[(i+1)%6]
        # A vertex strictly between the endpoints on their line lies on this boundary edge.
        turns += [(a,b,x) for x in range(6) if min(a,b)<x<max(a,b)]
        for j in range(i+2,6):
            if (j+1)%6==i:continue
            c,e=ring[j],ring[(j+1)%6]
            invalid.append(((a,b,c),(a,b,e),(c,e,a),(c,e,b)))
    tests.append((ring,invalid,turns,[tuple(ring[j] for j in q) for q in T]))
if __name__=='__main__':
    fam=all_families()
    w={int(i) for i in json.loads(Path(__file__).with_name('hex-witnesses.json').read_text())}
    print('total',len(fam),'unwitnessed',sorted(fam-w),'unaccounted',sorted(w-fam))
    assert fam==w


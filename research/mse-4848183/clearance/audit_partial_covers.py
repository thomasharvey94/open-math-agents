"""Independent replay of the missing-site support counts."""
from collections import Counter
from itertools import combinations,permutations,product
from math import gcd

points=list(product(range(3),repeat=3));full=(1<<27)-1
# Group all pairs by their normalized (direction, p cross direction) line coordinates.
lines={}
for i,j in combinations(range(27),2):
    p,q=points[i],points[j]; d=tuple(y-x for x,y in zip(p,q));scale=gcd(*d);d=tuple(x//scale for x in d)
    a,b,c=p;x,y,z=d;moment=(b*z-c*y,c*x-a*z,a*y-b*x)
    lines[d,moment]=lines.get((d,moment),0)|(1<<i)|(1<<j)
masks=sorted(lines.values()); assert Counter(m.bit_count() for m in masks)=={2:204,3:49}
through=[[i for i,m in enumerate(masks) if m>>p&1] for p in range(27)]
syms=[[points.index(tuple((2-q[k]) if reflected else q[k] for k,reflected in zip(perm,flips))) for q in points] for perm,flips in product(permutations(range(3)),product(range(2),repeat=3))]


def solve(holes,n,keep=False):
    omit=sum(1<<p for p in holes); selected=[]; covers=set()
    candidates=[[i for i in entries if not (masks[i]&omit)] for entries in through]
    def dfs(uncovered,slots):
        if not uncovered: covers.add(tuple(sorted(selected)));return
        k=uncovered.bit_count()
        if k>3*slots:return
        # Use greatest-numbered uncovered site, allow duplicates during traversal,
        # and deduplicate only completed support sets. No pruning by future triples.
        for i in candidates[uncovered.bit_length()-1]:
            left=uncovered & ~masks[i]
            if left.bit_count()>3*(slots-1):continue
            selected.append(i);dfs(left,slots-1);selected.pop()
    dfs(full&~omit,n);return covers if keep else len(covers)


def full_ten():
    small=solve((),10,keep=True)
    full_tens={s for s in small if len(s)==10}
    for nine in (s for s in small if len(s)==9):
        full_tens.update(tuple(sorted(nine+(l,))) for l in range(len(masks)) if l not in nine)
    mask_to_index={mask:i for i,mask in enumerate(masks)}
    line_permutations=[[mask_to_index[sum(1<<g[p] for p in range(27) if mask>>p&1)] for mask in masks] for g in syms]
    visited=set();orbits=0
    for row in full_tens:
        if row in visited:continue
        orbits+=1;visited.update(tuple(sorted(g[i] for i in row)) for g in line_permutations)
    assert visited==full_tens and (len(full_tens),orbits)==(24762,669)
    print(10,0,orbits,len(full_tens),flush=True)


if __name__=='__main__':
    full_ten()
    for m,k,expected in [(9,0,27),(9,1,0),(9,2,4831),(8,3,26),(10,1,822792)]:
        seen=set(); total=0;orbits=0
        for holes in combinations(range(27),k):
            if holes in seen:continue
            seen.update(tuple(sorted(g[p] for p in holes)) for g in syms)
            orbits+=1;total+=solve(holes,m)
        assert total==expected;print(m,k,orbits,total,flush=True)

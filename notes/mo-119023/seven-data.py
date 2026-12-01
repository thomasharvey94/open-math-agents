"""Generate lexicographic tables for the exact sign enumeration, for n=6 or 7."""
import sys
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
n=int(sys.argv[1])
root=Path(__file__).resolve().parent
tr=list(combinations(range(n),3))
@cache
def trees(i,j):
    if j==i+1:return [()]
    return [a+b+((i,k,j),) for k in range(i+1,j) for a in trees(i,k) for b in trees(k,j)]
T=trees(0,n-1)
def idx(t):
    return tr.index(tuple(sorted(t)))+len(tr)*(sum(a>b for a,b in combinations(t,2))%2)
with (root/f"tables-{n}.txt").open("w") as f:
    def write(*xs):print(*xs,file=f)
    write(n,len(tr),len(T))
    for t in T:write(sum(1<<idx(q) for q in t))
    rules=[list(map(tr.index,combinations(q,3))) for q in combinations(range(n),4)]
    write(len(rules))
    for q in rules:write(*q)
    rings=list(permutations(range(1,n)))
    write(len(rings))
    for ring in rings:
        p=(0,)+ring
        cross=[]; between=[]
        for i in range(n):
            a,b=p[i],p[(i+1)%n]
            between.extend(idx((a,b,k)) for k in range(min(a,b)+1,max(a,b)))
            for j in range(i+2,n):
                if (j+1)%n==i:continue
                c,d=p[j],p[(j+1)%n]
                cross.append(list(map(idx,[(a,b,c),(a,b,d),(c,d,a),(c,d,b)])))
        write(len(between),*between)
        write(len(cross),*(e for q in cross for e in q))
        write(*(idx(tuple(p[i] for i in q)) for q in tr))
    for sign in [1,-1]:
        for k in range(n):
            action=lambda t: {tuple(sorted((k+sign*x)%n for x in q)) for q in t}
            write(*(next(i for i,v in enumerate(T) if set(v)==action(t)) for t in T))


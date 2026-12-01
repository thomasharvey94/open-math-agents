"""Write triangulation face and diagonal tables for the graph-mask enumerator."""
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
n=int(sys.argv[1])
root=Path(__file__).resolve().parent
tr=list(combinations(range(n),3))
dg=[(i,j) for i,j in combinations(range(n),2) if 1<j-i<n-1]
@cache
def trees(i,j):
    if j==i+1:return [()]
    return [a+b+((i,k,j),) for k in range(i+1,j) for a in trees(i,k) for b in trees(k,j)]
t=trees(0,n-1)
with (root/f"graphs-input-{n}.txt").open("w") as f:
    print(n,len(t),file=f)
    for a in t:
        print(sum(1<<tr.index(q) for q in a),
              sum(1<<i for i,d in enumerate(dg) if any(set(d)<=set(q) for q in a)),file=f)


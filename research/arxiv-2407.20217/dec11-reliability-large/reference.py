"""Build the prescribed Petersen representative, with edge (0,1) distinguished."""
from collections import Counter
from sys import argv
n=int(argv[1])
assert n in (9,10,11)
edges=([(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
       +[(i+5,5+(i+2)%5) for i in range(5)])
if n==9:
    edges.remove((0,1))
    renumber=[0,0,1,2,3,4,5,6,7,8]
    edges=[(renumber[u],renumber[v]) for u,v in edges]
elif n==11:
    edges.remove((0,1))
    edges.extend([(0,10),(10,1)])
counts=Counter(tuple(sorted(pair)) for pair in edges)
print(n,len(counts),1,*(v for (u,w),m in sorted(counts.items()) for v in (u,w,m)))

"""Compute comparison targets from explicit balanced Petersen subdivisions."""
from itertools import combinations
from pathlib import Path
from math import prod
import sys

root=Path(__file__).parent
edges=sorted(tuple(sorted(e)) for e in ([(i,(i+1)%5) for i in range(5)]
    +[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)]))
front={2:[36],3:[1168],4:[212],5:[852,1362],6:[1818,3736],7:[1948,3768],
       8:[3930],9:[5877,7898],10:[12147],11:[12158],12:[16126],13:[16127]}
floors={2:3,3:3,4:4,5:4,6:5,7:5,8:4,9:4,10:3,11:3,12:3,13:3}
def connected(failed):
    graph=[[] for _ in range(10)]
    for i,(a,b) in enumerate(edges):
        if i not in failed: graph[a].append(b);graph[b].append(a)
    seen={0};queue=[0]
    while queue:
        for b in graph[queue.pop()]:
            if b not in seen: seen.add(b);queue.append(b)
    return len(seen)==10
def main():
    families={k:[s for s in combinations(range(15),k) if connected(s)] for k in range(2,7)}
    assert [len(v) for v in families.values()]==[105,445,1230,2172,2000]
    rows=[]
    for r,layouts in front.items():
        assert all(mask.bit_count()==r for mask in layouts)
        for q in range(1,floors[r]):
            for k,terms in families.items():
                if "--short" in sys.argv and (q!=1 or k not in (4,5)): continue
                target=min(sum(prod(q+((mask>>i)&1) for i in s) for s in terms) for mask in layouts)
                rows.append(f"{k} {q} {r} {target}")
    (root/'jobs.txt').write_text("\n".join(rows)+"\n",encoding="ascii")
if __name__=="__main__":main()

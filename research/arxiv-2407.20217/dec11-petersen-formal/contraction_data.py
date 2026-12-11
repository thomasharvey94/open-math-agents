"""Generate small forest witnesses for Lean; the Lean kernel checks every field."""
from pathlib import Path

EDGES = [(i,(i+1)%5) for i in range(5)]+[(i+5,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
SIX = [(2,2,0,0,5,3,1,3,4,1),(0,0,1,1,5,3,4,3,4,2)]
ZERO = [
    [0,1,2,3,5,6,7,8,10],[0,1,2,5,7,8,11,14],[0,1,2,5,8,9,14],
    [0,1,3,5,6,7],[0,2,5,6,14],
    *[[i for i,(u,v) in enumerate(EDGES) if label[u] == label[v]] for label in SIX],
    [0,13,7], [0,13], [0],
]


def records(zero):
    adjacency = [[] for _ in range(10)]
    for i in zero:
        u,v = EDGES[i]
        adjacency[u].append((v,i))
        adjacency[v].append((u,i))
    labels = [-1]*10
    parents = list(range(10))
    up = [0]*10
    depths = [0]*10
    n = 0
    for root in range(10):
        if labels[root] >= 0: continue
        labels[root] = n
        n += 1
        queue = [root]
        for u in queue:
            for v,e in adjacency[u]:
                if labels[v] >= 0: continue
                labels[v] = labels[u]
                parents[v], up[v], depths[v] = u,e,depths[u]+1
                queue.append(v)
    assert len(zero) == 10-n
    sides = [0]*15
    for e in zero:
        queue = [EDGES[e][0]]
        for a in queue:
            for b,i in adjacency[a]:
                if i != e and b not in queue: queue.append(b)
        assert EDGES[e][1] not in queue
        sides[e] = sum(1<<v for v in queue)
    mask = sum(1<<e for e in zero)
    return [mask],labels,parents,up,depths,sides


if __name__ == '__main__':
    data = list(zip(*(records(z) for z in ZERO)))
    for name,rows in zip(['zeroMasks','labels','parents','upEdges','depths','sides'],data):
        print(f'private def {name} : List (List ℕ) :=', str([list(row) for row in rows]))

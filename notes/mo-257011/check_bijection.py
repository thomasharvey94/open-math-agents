"""Exhaustively test the path formula against pattern avoidance and actual Young hooks."""
from itertools import combinations, product
from collections import deque

def involutions(S):
    if not S:
        yield {}
        return
    a, *tail = S
    for rest in involutions(tail):
        yield {a:a, **rest}
    for b in tail:
        for rest in involutions([c for c in tail if c != b]):
            yield {a:b, b:a, **rest}

def encode(h):
    n=len(h)-1
    return frozenset(j+(n+1)*k for j in range(1,n) for k in range(h[j]))

def inverse(B,n):
    h=[sum(b%(n+1)==j for b in B) for j in range(n+1)]
    queue=deque()
    p={}
    for j,(a,b) in enumerate(zip(h,h[1:]),1):
        if a<b: queue.append(j)
        elif a>b:
            i=queue.popleft()
            p[i],p[j]=j,i
        else: p[j]=j
    assert not queue
    return p

def actual_hooks(B):
    partition=[b-i for b,i in zip(sorted(B,reverse=True),range(len(B)-1,-1,-1))]
    return {row-j+sum(r>=j for r in partition[i+1:])+1
            for i,row in enumerate(partition) for j in range(1,row+1)}

def ideals(n):
    limit=n*n+n
    representable={0}
    for b in range(1,limit+1):
        if any(b-s in representable for s in (n,n+1,n+2)):
            representable.add(b)
    gaps=[b for b in range(1,limit+1) if b not in representable]
    choices=[frozenset()]
    for b in gaps:
        need={b-s for s in (n,n+1,n+2) if b>=s}
        choices += [v|{b} for v in choices if need<=v]
    return set(choices)

for n in range(1,11):
    image=set()
    tests=tuple(combinations(range(1,n+1),4))
    for p in involutions(list(range(1,n+1))):
        if any(p[a]>p[b]>p[c]>p[d] for a,b,c,d in tests): continue
        h=[sum(i<=j<p[i] for i in p) for j in range(n+1)]
        B=encode(h)
        assert inverse(B,n)==p and B not in image
        assert not ({n,n+1,n+2} & actual_hooks(B))
        image.add(B)
    assert image==ideals(n)
    print(n,len(image))


"""Exhaustive iid all-terminal reliability for 1..5 vertices and m=n+5."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from math import comb


def components(n,edges):
    labels=list(range(n))
    for u,v in edges:
        i,j=labels[u],labels[v]
        if i!=j:
            labels=[i if x==j else x for x in labels]
    return tuple(labels)


def profile(n,edges):
    out=[]
    for j in range(n-1,len(edges)+1):
        out.append(sum(len(set(components(n,subset)))==1
                       for subset in combinations(edges,j)))
    return tuple(out)


def petersen_witness(n,target):
    base=tuple((j,(j+1)%5) for j in range(5))+tuple((5+j,5+(j+2)%5) for j in range(5))+tuple((j,5+j) for j in range(5))
    for zero in combinations(range(15),10-n):
        labels=components(10,[base[j] for j in zero])
        roots=sorted(set(labels))
        if len(roots)!=n: continue
        for order in permutations(range(n)):
            q=tuple(order[roots.index(j)] for j in labels)
            edges=sorted(tuple(sorted((q[u],q[v]))) for j,(u,v) in enumerate(base) if j not in zero)
            if edges==sorted(target):
                return q,zero
    raise AssertionError("no witness")


def examine(n):
    m=n+5
    pairs=tuple(combinations(range(n),2)) if n>1 else ((0,0),)
    renamings=[tuple(pairs.index(tuple(sorted((perm[u],perm[v])))) for u,v in pairs)
               for perm in permutations(range(n))]
    known=set()
    profiles=Counter()
    graphs={}
    labelled=0
    for code in combinations_with_replacement(range(len(pairs)),m):
        if code in known: continue
        orbit={tuple(sorted(r[t] for t in code)) for r in renamings}
        known.update(orbit)
        edges=tuple(pairs[i] for i in code)
        if len(set(components(n,edges)))!=1: continue
        counts=profile(n,edges)
        labelled+=len(orbit)
        profiles[counts]+=1
        graphs[counts]=edges
    assert len(known)==comb(len(pairs)+m-1,m)
    upper=tuple(map(max,zip(*profiles)))
    assert profiles[upper]==1
    target=graphs[upper]
    contraction=petersen_witness(n,target)
    print(n, "connected labeled/classes/profiles",labelled,sum(profiles.values()),len(profiles))
    print("counts",upper,"edges",target,"map and zero edges",contraction)
    return upper


def stretched_profile(counts,ell):
    return tuple(v*ell**(len(counts)-1-i) for i,v in enumerate(counts))


def stretch(n,edges,ell):
    out=[]
    head=n
    for u,v in edges:
        chain=[u]+list(range(head,head+ell-1))+[v]
        out.extend(zip(chain,chain[1:]))
        head+=ell-1
    return head,tuple(out)


if __name__=="__main__":
    for n in range(1,6):
        examine(n)
    for n,edges in ((1,((0,0),(0,0))), (2,((0,1),(0,1),(0,1))),
                    (3,((0,1),(1,2),(1,2),(0,0)))):
        for ell in range(1,4):
            assert profile(*stretch(n,edges,ell))==stretched_profile(profile(n,edges),ell)

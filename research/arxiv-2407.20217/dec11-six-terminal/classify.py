"""Enumerate connected loopless six-terminal multigraphs with eleven labeled links.
Isomorphic simple supports are collapsed before assigning positive multiplicities.
No external dependencies.
"""
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import hashlib
import json

N,M=6,11
PAIRS=tuple(combinations(range(N),2))


def connected(edges):
    seen={0}
    for _ in range(N-1):
        for a,b in edges:
            if a in seen or b in seen: seen.update((a,b))
    return len(seen)==N


def supports():
    renamings=[tuple(1<<PAIRS.index(tuple(sorted((perm[a],perm[b])))) for a,b in PAIRS)
               for perm in permutations(range(N))]
    visited=set()
    for m in range(1<<len(PAIRS)):
        if m in visited or not N-1<=m.bit_count()<=M: continue
        inds=[j for j in range(len(PAIRS)) if m>>j&1]
        edges=tuple(PAIRS[j] for j in inds)
        orbit={sum(p[j] for j in inds) for p in renamings}
        visited.update(orbit)
        if connected(edges):
            action=[]
            for p in renamings:
                images=tuple(p[j].bit_length()-1 for j in inds)
                if set(images)==set(inds):
                    action.append(tuple(inds.index(j) for j in images))
            yield edges,len(orbit),action


def compositions(total,n):
    for cuts in combinations(range(1,total),n-1):
        ends=(0,)+cuts+(total,)
        yield tuple(y-x for x,y in zip(ends,ends[1:]))


SUBSETS=tuple((s&(s-1),(s&-s).bit_length()-1,s.bit_count()) for s in range(1,1<<M))


def count_connected(connected_supports,mults):
    bundle=[1<<j for j,m in enumerate(mults) for _ in range(m)]
    masks=[0]*(1<<M)
    counts=[0]*(M+1)
    for s,(parent,edge,size) in enumerate(SUBSETS,1):
        mask=masks[parent]|bundle[edge]
        masks[s]=mask
        counts[size]+=connected_supports[mask]
    assert not any(counts[:N-1])
    return tuple(counts[N-1:])


def dominates(a,b):
    return all(x>=y for x,y in zip(a,b))


def petersen_quotient(target_edges):
    target=set(target_edges)
    petersen=[(j,(j+1)%5) for j in range(5)]
    petersen.extend((5+j,5+(j+2)%5) for j in range(5))
    petersen.extend((j,5+j) for j in range(5))
    for contract in combinations(range(15),4):
        group=list(range(10))
        for idx in contract:
            a,b=petersen[idx]
            x,y=group[a],group[b]
            group=[x if v==y else v for v in group]
        groups=sorted(set(group))
        if len(groups)!=6: continue
        compressed=[groups.index(v) for v in group]
        quotient={tuple(sorted((compressed[a],compressed[b]))) for j,(a,b) in enumerate(petersen)
                  if j not in contract}
        if len(quotient)!=11 or any(a==b for a,b in quotient): continue
        for perm in permutations(range(6)):
            if {tuple(sorted((perm[a],perm[b]))) for a,b in quotient}==target:
                return tuple(perm[v] for v in compressed)
    raise AssertionError("no Petersen contraction witness")


def main():
    frontier={}
    profiles=Counter()
    labeled_profiles=Counter()
    support_count=checked=labeled=classes=0
    for edges,orbit,action in supports():
        support_count+=1
        connected_supports=[connected([e for j,e in enumerate(edges) if mask>>j&1])
                            for mask in range(1<<len(edges))]
        covered=set()
        for mult in compositions(M,len(edges)):
            checked+=1
            labeled+=orbit
            if mult in covered: continue
            classes+=1
            mult_orbit={tuple(mult[j] for j in p) for p in action}
            covered.update(mult_orbit)
            counts=count_connected(connected_supports,mult)
            profiles[counts]+=1
            labeled_profiles[counts]+=len(mult_orbit)*orbit
            if counts in frontier:
                frontier[counts].append((edges,mult))
            elif not any(dominates(t,counts) for t in frontier):
                frontier={t:x for t,x in frontier.items() if not dominates(counts,t)}
                frontier[counts]=[(edges,mult)]
    assert sum(labeled_profiles.values())==labeled
    print("supports, assignments, labeled connected graphs, isomorphism classes, distinct profiles",
          support_count,checked,labeled,classes,len(profiles))
    for t,graphs in sorted(frontier.items()):
        print("undominated",t,"descriptions",len(graphs),"graph",graphs[0])
        print("Petersen quotient map",petersen_quotient(graphs[0][0]))
    assert (support_count,checked,labeled,len(profiles))==(103,12215,3385140,927)
    expected={(224,370,310,163,55,11,1),(225,368,309,163,55,11,1)}
    assert set(frontier)==expected and all(len(v)==1 for v in frontier.values())
    assert all(any(dominates(f,v) for f in frontier) for v in profiles)
    rows=[[*profile,profiles[profile]] for profile in sorted(profiles)]
    document=json.dumps(rows,separators=(",",":"))
    print("unlabeled profile histogram SHA256",hashlib.sha256(document.encode()).hexdigest())
    output=Path(__file__).with_name("profiles.json")
    output.write_text(document+"\n",encoding="utf8")
    return frontier


if __name__=="__main__":
    main()

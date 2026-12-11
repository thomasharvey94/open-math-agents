"""Check equality up to isomorphism, including small integer zeros of Newton weights."""
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

import networkx as nx


def dominates(a,b):
    return all(x>=y for x,y in zip(a,b))


def newton(values):
    coefficients=[]
    for k,row in enumerate(zip(*values)):
        level=list(row)
        for _ in range(k+1):
            coefficients.append(level[0])
            level=[b-a for a,b in zip(level,level[1:])]
    return tuple(coefficients)


def run():
    g=nx.petersen_graph()
    edges=sorted(tuple(sorted(e)) for e in g.edges())
    actions=[[edges.index(tuple(sorted((perm[u],perm[v])))) for u,v in edges]
             for perm in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    assert len(actions)==120
    cut_masks={sum(1<<i for i,(u,v) in enumerate(edges) if ((side>>u)^(side>>v))&1)
               for side in range(1,1023,2)}
    families=[[] for _ in range(7)]
    for k,family in enumerate(families):
        for f in combinations(range(15),k):
            mask=sum(1<<i for i in f)
            if all((mask&cut)!=cut for cut in cut_masks):
                family.append(mask)
    all_masks=range((1<<15)-1)
    seen=set()
    buckets=defaultdict(list)
    for mask in all_masks:
        if mask in seen:
            continue
        indices=[i for i in range(15) if mask>>i&1]
        orbit={sum(1<<perm[i] for i in indices) for perm in actions}
        assert mask==min(orbit)
        seen.update(orbit)
        rows=[]
        for k,family in enumerate(families):
            hist=[0]*(k+1)
            for f in family:
                hist[(mask&f).bit_count()]+=1
            rows.append([sum(n*(q+1)**j*q**(k-j) for j,n in enumerate(hist))
                         for q in range(1,8)])
        values=list(zip(*rows))
        buckets[len(indices)].append((mask,orbit,values))
    assert len(seen)==len(all_masks)
    front=json.loads((Path(__file__).resolve().parents[1]/'dec11-petersen-density'/'frontier.json').read_text())
    for r,orbits in sorted(buckets.items()):
        ids={mask for mask,orbit,values in orbits if any(x['mask'] in orbit for x in front[r])}
        reference_values={tuple(values) for mask,orbit,values in orbits if mask in ids}
        assert len(reference_values)==len(ids)
        refs=[newton(values) for values in reference_values]
        assert all(mask in ids or tuple(values) not in reference_values
                   for mask,orbit,values in orbits)
        assert all(any(dominates(ref,newton(values)) for ref in refs)
                   for _,_,values in orbits)
        possible={}
        for idx in range(7):
            maximal=set()
            for mask,orbit,values in orbits:
                v=values[idx]
                if not any(w[idx]!=v and dominates(w[idx],v) for _,_,w in orbits):
                    maximal.add(mask)
            possible[idx+1]=sorted(maximal)
            assert maximal<=ids,(r,idx+1,maximal,ids)
        if len(ids)==2:
            first,second=front[r]
            delta=[[a-b for a,b in zip(left,right)]
                   for left,right in zip(first['newton'],second['newton'])]
            assert all(v==0 for row in delta[:3] for v in row)
            assert all(row[0]>0 and min(row)>=0 for row in delta[3:6])
            last=delta[6]
            assert last[0]<0
            if r in (5,7):
                assert last[0]+last[1]>0 and min(last[1:])>=0
            else:
                assert r in (6,9) and max(last)<=0
        print(r,possible)
    # After q=7 all seven Newton weights binom(q-1,j), j=0..6, are
    # strictly positive. Weak componentwise domination of Newton signatures
    # is proved above. At least one coefficient difference stays strictly
    # positive unless the signatures match, which is checked orbit by orbit.


if __name__=='__main__':
    run()

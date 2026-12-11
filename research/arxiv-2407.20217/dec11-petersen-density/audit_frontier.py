"""Audit every balanced profile by direct deletion-set counts and graph symmetries."""
import json
from itertools import combinations
from math import comb
from pathlib import Path

import networkx as nx


def main():
    graph = nx.petersen_graph()
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    actions = [[edges.index(tuple(sorted((perm[u],perm[v])))) for u,v in edges]
               for perm in nx.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter()]
    assert len(actions) == 120
    cuts = set()
    for vertices in range(1,1023,2):
        cuts.add(sum(1<<i for i,(u,v) in enumerate(edges)
                     if ((vertices>>u)^(vertices>>v))&1))
    eligible = [[] for _ in range(7)]
    for k, group in enumerate(eligible):
        for subset in combinations(range(15),k):
            mask = sum(1<<i for i in subset)
            if all(mask & cut != cut for cut in cuts):
                group.append(mask)
    with Path(__file__).with_name('frontier.json').open() as src:
        front = json.load(src)
    seen = {}
    count = 0
    for mask in range((1<<15)-1):
        if mask in seen:
            continue
        count += 1
        long = [i for i in range(15) if mask>>i & 1]
        signature = []
        for k,group in enumerate(eligible):
            hist = [0]*(k+1)
            for deleted in group:
                hist[(mask & deleted).bit_count()] += 1
            values = [sum(n*(q+1)**j*q**(k-j) for j,n in enumerate(hist))
                      for q in range(1,k+2)]
            signature.append([sum((-1)**(j-l)*comb(j,l)*values[l] for l in range(j+1))
                              for j in range(k+1)])
        assert any(all(a >= b for row,other in zip(candidate['newton'],signature)
                       for a,b in zip(row,other)) for candidate in front[len(long)])
        for perm in actions:
            orbit_mask = sum(1<<perm[i] for i in long)
            seen[orbit_mask] = signature
    assert len(seen) == (1<<15)-1
    assert all(seen[row['mask']] == row['newton'] for rows in front for row in rows)
    print(count,'balanced isomorphism classes audited against',sum(map(len,front)),'profiles.')


if __name__ == '__main__':
    main()

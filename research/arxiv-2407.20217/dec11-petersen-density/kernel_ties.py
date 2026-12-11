"""Exclude every other strictly positive balanced kernel by a spanning-tree comparison."""
import json
from pathlib import Path

import networkx as nx

from balanced_frontier import differences
from certify import independence, mincut
from design_gap import balanced_counts


def main():
    here = Path(__file__).parent
    templates = json.loads((here.parent/'dec11-other-residues/templates.json').read_text())
    masks = {int(r):sum(1<<i for i in edges) for r,edges in templates.items()}
    masks.update({0:0,1:1,14:(1<<15)-2})
    petersen = nx.petersen_graph()
    trees = independence(petersen)[6]
    baseline = [balanced_counts(q,6,trees) for q in range(1,8)]
    targets = [[table[masks[r]] for table in baseline] for r in range(15)]
    checked = 0
    smallest = [None]*15
    for g in nx.read_graph6(here/'cubic10.g6'):
        if mincut(g)<3 or nx.is_isomorphic(g,petersen):
            continue
        terms = independence(g)[6]
        tables = [balanced_counts(q,6,terms) for q in range(1,8)]
        for mask in range((1<<15)-1):
            r = mask.bit_count()
            seq = [v-table[mask] for v,table in zip(targets[r],tables)]
            diff = differences(seq)
            if diff[0] <= 0 or min(diff) < 0:
                raise ValueError((nx.to_graph6_bytes(g),r,mask,diff))
            smallest[r] = diff[0] if smallest[r] is None else min(diff[0],smallest[r])
        checked += 1
    assert checked == 13
    print('Checked', checked*((1<<15)-1),'balanced competing allocations at all positive scales.')
    print('Smallest tree-count advantages at the first scale:',smallest)


if __name__ == '__main__':
    main()

"""Pareto-certify balanced Peter­sen layouts at all positive integer chain scales."""
from collections import defaultdict
from fractions import Fraction
from math import comb
import json
from pathlib import Path

import networkx as nx

from certify import independence
from design_gap import balanced_counts


def differences(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return tuple(out)


def reconstruct(signature, q):
    return [sum(value*comb(q-1,j) for j,value in enumerate(level))
            for level in signature]


def dominates(a, b):
    return all(x >= y for row,other in zip(a,b) for x,y in zip(row,other))


def frontier():
    graph = nx.petersen_graph()
    families = independence(graph)
    signatures = [[] for _ in range(1 << 15)]
    for k, family in enumerate(families):
        tables = [balanced_counts(q,k,family) for q in range(1,k+2)]
        for mask, sig in enumerate(signatures):
            sig.append(differences([table[mask] for table in tables]))
    by_residue = [defaultdict(list) for _ in range(15)]
    for mask, sig in enumerate(signatures[:-1]):
        by_residue[mask.bit_count()][tuple(sig)].append(mask)
    output = []
    for r, classes in enumerate(by_residue):
        kept = [a for a in classes if not any(
            b != a and dominates(b,a) for b in classes)]
        assert all(any(dominates(b,a) for b in kept) for a in classes)
        rows = [{'mask':classes[a][0], 'copies':len(classes[a]), 'newton':a}
                for a in kept]
        output.append(rows)
        print(r, 'distinct',len(classes),'sufficient',len(rows),
              'representative masks',[row['mask'] for row in rows],flush=True)
    return output


if __name__ == '__main__':
    output = frontier()
    path = Path(__file__).with_name('frontier.json')
    path.write_text(json.dumps(output, separators=(',',':'))+'\n')

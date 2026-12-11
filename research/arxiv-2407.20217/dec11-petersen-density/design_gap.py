"""Choose a balanced Petersen layout and bound its gap to the global optimum."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import comb

import networkx as nx

from certify import TARGET, independence


def mean_factor(q, r, k):
    """Mean product on any k named edges of a uniformly random balanced layout."""
    return sum(Fraction(comb(k, j) * comb(15-k, r-j), comb(15, r))
               * (q+1)**j * q**(k-j)
               for j in range(max(0, r+k-15), min(k, r)+1))


def balanced_counts(q, k, family):
    """All balanced masks, using two subset sums on the 15-dimensional cube."""
    table = [0] * (1 << 15)
    for failed in family:
        table[sum(1 << edge for edge in failed)] = 1
    # table[S] becomes the number of eligible failed k-sets containing S.
    for i in range(15):
        step = 1 << i
        for base in range(0, len(table), 2*step):
            for j in range(base, base+step):
                table[j] += table[j+step]
    for mask, count in enumerate(table):
        if count:
            table[mask] = count * q**(k-mask.bit_count())
    # Expand each product by choosing the factors that contribute a bonus unit.
    for i in range(15):
        step = 1 << i
        for base in range(0, len(table), 2*step):
            for j in range(base, base+step):
                table[j+step] += table[j]
    return table


def choose(m, weights):
    """weights[k] multiplies the connected k-deletion count, not its frequency."""
    if m < 15 or len(weights) != 7 or any(w < 0 for w in weights):
        raise ValueError("Use at least 15 links and seven nonnegative weights")
    q, r = divmod(m, 15)
    graph = nx.petersen_graph()
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    families = independence(graph)
    assert tuple(map(len, families)) == TARGET
    masks = [sum(1 << i for i in group) for group in combinations(range(15), r)]
    tables = [balanced_counts(q, k, family) for k, family in enumerate(families)]
    for k, table in enumerate(tables):
        assert sum(table[mask] for mask in masks) == len(masks)*TARGET[k]*mean_factor(q,r,k)
    score = lambda counts: sum(w*c for w,c in zip(weights, counts))
    profiles = {tuple(table[mask] for table in tables): mask for mask in masks}
    best = max(profiles, key=score)
    witness = profiles[best]
    upper = [min(comb(m,k), int(c*Fraction(m,15)**k)) for k,c in enumerate(TARGET)]
    upper[2] = best[2]  # e_2 is maximized by balancing the integral lengths.
    assert all(l <= u for l,u in zip(best,upper))
    return [(a,b,q+((witness >> i)&1)) for i,(a,b) in enumerate(edges)], best, score(best), score(upper)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('links', type=int)
    law = parser.add_mutually_exclusive_group(required=True)
    law.add_argument('--survival', type=Fraction)
    law.add_argument('--failed', type=int, help='Exactly this many uniformly located failures')
    args = parser.parse_args()
    if args.links < 15:
        parser.error('Use 15 or more links')
    if args.survival is not None:
        p = args.survival
        if not 0 <= p <= 1:
            parser.error('Survival must be in [0,1]')
        weights = [p**(args.links-k)*(1-p)**k for k in range(7)]
    else:
        if not 0 <= args.failed <= args.links:
            parser.error('Failure count outside network size')
        weights = [Fraction(1,comb(args.links,k)) if k == args.failed else 0 for k in range(7)]
    edges, counts, low, high = choose(args.links, weights)
    print('Junction endpoints and chain lengths:', edges)
    print('Connected outcomes for 0 through 6 failed links:', counts)
    print('Achieved probability:', float(low), 'global upper bound:', float(min(1,high)))
    print('Maximum possible improvement (percentage points):', float(100*(min(1,high)-low)))

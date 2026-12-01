"""Exact one- and two-vertex extension certificates for the six McKay cores."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json


def model(k, deleted):
    sizes = (k, k + 1, k, k + 1, k + 1)
    part = tuple(i for i, size in enumerate(sizes) for _ in range(size))
    cells = tuple(sum(1 << v for v, p in enumerate(part) if p == i) for i in range(5))
    deleted_pairs = tuple((3 * k + 1 + j, 4 * k + 2 + j) for j in range(deleted))
    edges = {(a, b) for a, b in combinations(range(len(part)), 2)
             if (part[a] - part[b]) % 5 in (1, 4)} - set(deleted_pairs)
    return part, cells, deleted_pairs, edges


def enumerate_independent(n, edges):
    adjacent = [0] * n
    for a, b in edges:
        adjacent[a] |= 1 << b
        adjacent[b] |= 1 << a

    def visit(chosen, remaining):
        yield chosen
        while remaining:
            point = remaining & -remaining
            remaining ^= point
            yield from visit(chosen | point, remaining & ~adjacent[point.bit_length() - 1])

    return list(visit(0, (1 << n) - 1))


def cut_loss(edges, cut):
    return sum(((cut >> a) ^ (cut >> b)) & 1 == 0 for a, b in edges)


def interface_color(i, t):
    # The only monochromatic interface is i to i+1 in cyclic order.
    return ((t - i - 1) % 5) % 2


def check(k, deleted):
    part, cells, removed, edges = model(k, deleted)
    n = len(part)
    independent = enumerate_independent(n, edges)
    ordinary = [cells[(i - 1) % 5] | cells[(i + 1) % 5] for i in range(5)]
    special = [cells[1] | (1 << d) | (1 << e) for d, e in removed]
    covers = ordinary + special
    masks = [sum(interface_color(i, p) << v for v, p in enumerate(part)) for i in range(5)]
    # For the exceptional marking flip the unmatched-color endpoint of C--D.
    masks.extend(masks[2] ^ (1 << d) for d, _ in removed)
    core_cost = k * (k + 1)
    optimal = [m for m in masks if cut_loss(edges, m) == core_cost]
    for s in independent:
        assert any(s & ~h == 0 for h in covers)
    for h in covers:
        assert h in independent
        assert any((h & c) in (0, h) for c in optimal)
    assert len(set(covers)) == len(covers)
    assert all(not any(h != z and h & ~z == 0 for z in covers) for h in covers)

    # Edge-disjoint odd cycles give the matching lower bound for every marking.
    packed = set()
    starts = [next(i for i, p in enumerate(part) if p == j) for j in range(5)]
    for i in range(k):
        for j in range(k + 1):
            cycle = [starts[0] + i, starts[1] + j, starts[2] + i,
                     starts[3] + j, starts[4] + (i + j + 1) % (k + 1)]
            cycle_edges = {tuple(sorted(pair)) for pair in zip(cycle, cycle[1:] + cycle[:1])}
            assert cycle_edges <= edges and not cycle_edges & packed
            packed |= cycle_edges

    target = (k + 1) ** 2
    high_counts = Counter()
    equal = []
    for adjacent in (0, 1):
        # Remove the vertex with smaller degree last. Its cheaper color leaves
        # at most floor(degree/2) extra edges, and the first vertex is free.
        high = [s for s in independent if s.bit_count() + adjacent >= 2 * (k + 1)]
        for a in high:
            for b in high:
                if adjacent and a & b:
                    continue
                at, = [i for i, h in enumerate(ordinary) if a & ~h == 0]
                bt, = [i for i, h in enumerate(ordinary) if b & ~h == 0]
                assert not adjacent or (at - bt) % 5 in (1, 4)
                high_counts[adjacent] += 1
                outer = {(v, n) for v in range(n) if a >> v & 1}
                outer |= {(v, n + 1) for v in range(n) if b >> v & 1}
                if adjacent:
                    outer.add((n, n + 1))
                losses = [cut_loss(edges | outer, sum(interface_color(i, p) << v
                              for v, p in enumerate((*part, at, bt)))) for i in range(5)]
                assert min(losses) <= target
                if min(losses) == target:
                    assert deleted == 0 and not adjacent and {at, bt} == {0, 2}
                    assert a == ordinary[at] and b == ordinary[bt]
                    equal.append((at, bt))
    assert len(equal) == (2 if deleted == 0 else 0)
    return dict(k=k, deleted=deleted, independent_sets=len(independent),
                maximal_sets=len(covers), one_vertex_loss=core_cost,
                high_nonadjacent_pairs=high_counts[0], high_adjacent_pairs=high_counts[1],
                balanced_extensions=len(equal))


if __name__ == "__main__":
    result = [check(4, m) for m in range(6)]
    print(json.dumps(result, indent=2))

"""Certify a planar five-site selection using integer bounds on square roots."""

from itertools import combinations
from math import isqrt


SITES = ((0, 0), (6, 2), (4, 0), (0, 1), (3, 3))
SCALE = 10**8


def length(a, b):
    square = sum((x - y) ** 2 for x, y in zip(SITES[a], SITES[b])) * SCALE**2
    lower = isqrt(square)
    return lower, lower + (lower**2 != square)


def totals(edges):
    lengths = [length(a, b) for a, b in edges]
    return tuple(sum(values) for values in zip(*lengths))


def tree_costs(vertices):
    for edges in combinations(combinations(vertices, 2), 3):
        reached = {vertices[0]}
        for _ in range(3):
            for a, b in edges:
                if a in reached or b in reached:
                    reached.update((a, b))
        if len(reached) == 4:
            yield totals(edges)


def certified_winner(scores):
    winner = max(scores, key=lambda candidate: scores[candidate][0])
    assert all(scores[loser][1] < scores[winner][0] for loser in scores if loser != winner)
    return winner


def solve():
    vertices = range(len(SITES))
    chosen = list(certified_winner({edge: length(*edge) for edge in combinations(vertices, 2)}))
    while len(chosen) < 4:
        gains = {v: totals([(v, u) for u in chosen]) for v in vertices if v not in chosen}
        chosen.append(certified_winner(gains))

    trees, pairs = {}, {}
    for selected in combinations(vertices, 4):
        weights = list(tree_costs(selected))
        assert len(weights) == 16
        trees[selected] = min(lo for lo, hi in weights), min(hi for lo, hi in weights)
        pairs[selected] = totals(combinations(selected, 2))

    greedy_set = tuple(sorted(chosen))
    best_tree = certified_winner(trees)
    assert certified_winner(pairs) == greedy_set == (0, 1, 3, 4)
    assert best_tree == (0, 1, 2, 4)
    greedy_upper, optimum_lower = trees[greedy_set][1], trees[best_tree][0]
    assert greedy_upper * 100 < 78 * optimum_lower
    print("Greedy order", chosen)
    print("Tree lengths bracketed in units of 1/100000000")
    print("Greedy", trees[greedy_set], "optimum", trees[best_tree])


if __name__ == "__main__":
    solve()

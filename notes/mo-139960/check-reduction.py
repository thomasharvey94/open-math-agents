"""Exhaustively compare PARTITION and exact row selection on small instances."""

from itertools import combinations, combinations_with_replacement
from math import comb


def encoded_rows(weights):
    n = len(weights)
    b = 4 * (n + sum(weights) + 1)
    plus, minus, large_y, small_y = [], [], [], []
    for i, a in enumerate(weights):
        large = b ** (n + i + 1)
        small = a * b ** (n - i - 1)
        plus.append((large + small, 0))
        minus.append((large - small, 0))
        large_y.append((0, large))
        small_y.append((0, small))
    return plus + minus + large_y + small_y


def partition_exists(weights):
    return any(2 * sum(part) == sum(weights)
               for size in range(len(weights) + 1)
               for part in combinations(weights, size))


def exact_count(weights):
    rows = encoded_rows(weights)
    return sum(sum(x*x for x,y in chosen) == sum(y*y for x,y in chosen)
               for chosen in combinations(rows, 3 * len(weights)))


if __name__ == "__main__":
    checked = subsets = 0
    for n in range(1, 5):
        for weights in combinations_with_replacement(range(1, 5), n):
            yes = partition_exists(weights)
            assert (exact_count(weights) > 0) == yes
            checked += 1
            subsets += comb(4*n,3*n)
    print(f"{checked} instances, {subsets:,} complete row selections verified.")
    for weights in ((1,2,3), (1,2,4)):
        n=len(weights)
        print(f"{weights}: {exact_count(weights)} of {comb(4*n,3*n)} subsets have condition number 1.")

"""Enclose a four-link sum-rate optimum using exact rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations, count
from math import lcm, log2, prod


# Rows are transmitters, columns receivers. Each entry is in hundredths.
GAIN = ((5, 3, 75, 110), (8, 12, 65, 140),
        (95, 82, 7, 38), (109, 115, 61, 18))
POWER = F(4)


def factors(x):
    den = tuple(1 + sum(F(row[i], 100) * t for row, t in zip(GAIN, x))
                for i in range(len(GAIN)))
    return tuple(d + p for d, p in zip(den, x)), den


def capacity_product(x):
    num, den = factors(x)
    return prod(num) / prod(den)


def multiply(forms):
    dimension = len(forms[0])
    terms = {(0,) * dimension: 1}
    for form in forms:
        out = defaultdict(int)
        for power, coefficient in terms.items():
            for i, value in enumerate(form):
                exponent = power[:i] + (power[i] + 1,) + power[i+1:]
                out[exponent] += coefficient * value
        terms = out
    return terms


def enclosure(vertices):
    nums, dens = zip(*(factors(v) for v in vertices))
    scale = lcm(*(a.denominator for column in (*nums, *dens) for a in column))
    def to_product(columns):
        forms = [tuple(int(a * scale) for a in row) for row in zip(*columns)]
        return multiply(forms)
    n, d = to_product(nums), to_product(dens)
    return max(F(c, d[t]) for t, c in n.items())


def split(vertices):
    i, j = max(combinations(range(len(vertices)), 2),
               key=lambda ij: sum((a-b)**2 for a, b in zip(vertices[ij[0]], vertices[ij[1]])))
    mid = tuple((a+b)/2 for a, b in zip(vertices[i], vertices[j]))
    def replace(k):
        return vertices[:k] + (mid,) + vertices[k+1:]
    return (replace(i), replace(j)), mid


def certify(relative_tolerance=F(1, 100_000)):
    n = len(GAIN)
    simplex = tuple(tuple(POWER if i == j else F(0) for j in range(n)) for i in range(n))
    serial = count()
    candidates = [(-enclosure(simplex), next(serial), simplex)]
    feasible = max(simplex, key=capacity_product)
    best = capacity_product(feasible)
    visited = 1
    while candidates and -candidates[0][0] > best * (1 + relative_tolerance):
        _, _, vertices = heappop(candidates)
        children, midpoint = split(vertices)
        value = capacity_product(midpoint)
        if value > best:
            best, feasible = value, midpoint
        for child in children:
            upper = enclosure(child)
            visited += 1
            if upper > best:
                heappush(candidates, (-upper, next(serial), child))
    upper = max(best, -candidates[0][0]) if candidates else best
    assert all(p >= 0 for p in feasible) and sum(feasible) == POWER
    assert best == capacity_product(feasible) and best <= upper <= best * (1 + relative_tolerance)
    return feasible, best, upper, visited


if __name__ == "__main__":
    feasible, lower, upper, visited = certify()
    assert lower**25 > 2**68 and upper**100 < 2**273
    # log(1+t) <= t, and log(2) > 2/3 from its atanh series.
    assert F(3, 2) * (upper/lower - 1) < F(1, 100_000)
    print("Feasible powers:", [str(x) for x in feasible])
    print("Exact bounds on the throughput product:", lower, upper)
    print("Throughput bounds (bits/s/Hz):", log2(lower), log2(upper))
    print("Simplices examined:", visited)

"""Exact conditional scan polynomials for uncertain or irrational widths.

For q < T/window < q+1, the Bernstein parameter is
p=(q+1)*(1-q*window/T). The coefficients below are rational.
This independent enumeration is intended for small total arrival counts.
"""
from fractions import Fraction
from itertools import product
from math import lcm


def bernstein_coefficients(q, count, arrivals):
    if type(q) is not int or q < 1 or any(type(v) is not int or v < 0 for v in (count, arrivals)):
        raise ValueError("Require positive integer q and nonnegative integer counts")
    weights = []
    for early in range(arrivals + 1):
        late = arrivals - early
        scale = lcm(early+1, late+1)
        width, horizon = 2*scale, (2*q+1)*scale
        early_offsets = [(i+1)*scale//(early+1) for i in range(early)]
        late_offsets = [scale+(i+1)*scale//(late+1) for i in range(late)]
        accepted = 0
        for ec in product(range(q+1), repeat=early):
            first = [width*c+s for c,s in zip(ec,early_offsets)]
            for lc in product(range(q), repeat=late):
                xs = first + [width*c+s for c,s in zip(lc,late_offsets)]
                starts = {0, *xs, *(a-width for a in xs)}
                accepted += any(sum(t < a <= t+width for a in xs) == count
                                for t in starts if 0 <= t <= horizon-width)
        weights.append(Fraction(accepted, (q+1)**early * q**late))
    return tuple(weights)


def split(coefficients, p):
    """Bernstein coefficients on the left and right subintervals split at p."""
    p = Fraction(p)
    if not 0 <= p <= 1 or not coefficients:
        raise ValueError("Supply a nonempty coefficient list and p in [0,1]")
    row = tuple(map(Fraction, coefficients))
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = tuple((1-p)*a+p*b for a,b in zip(row,row[1:]))
        left.append(row[0])
        right.append(row[-1])
    return tuple(left), tuple(reversed(right))


def bounds(coefficients, lo, hi):
    """Enclose the polynomial on the entire rational parameter interval."""
    lo, hi = Fraction(lo), Fraction(hi)
    if not 0 <= lo <= hi <= 1:
        raise ValueError("Require 0 <= lo <= hi <= 1")
    if hi == 0:
        return coefficients[0], coefficients[0]
    left, _ = split(coefficients, hi)
    _, restricted = split(left, lo/hi)
    return min(restricted), max(restricted)

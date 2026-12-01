"""Exact separation of the compact polygon for a Boolean formula.

Return None for membership. Otherwise return integers (a,b,c) with
a*x+b*y > c at the query and a*u+b*v <= c throughout the polygon.
"""
from fractions import Fraction
from itertools import product


def separate(k, evaluate, x, y):
    n = 1 << k
    if x < 0:
        return -1, 0, 0
    if x > n:
        return 1, 0, n
    if y < 0:
        return 0, -1, 0
    if y > n*n+1:
        return 0, 1, n*n+1

    def height(i):
        lifted = i < n and evaluate(tuple(bool((i >> j) & 1) for j in range(k)))
        return i*i + int(lifted)

    i = min(x.numerator // x.denominator, n-1)
    left = height(i)
    slope = height(i+1) - left
    intercept = left - slope*i
    if y < slope*x + intercept:
        return slope, -1, -intercept
    return None


def check(k, evaluate):
    n = 1 << k
    truth = [evaluate(z) for z in product([False, True], repeat=k)]
    columns = range(n+1)
    cap = n*n+1
    vertices = [(i, i*i + (i < n and evaluate(
        tuple(bool((i >> j) & 1) for j in range(k))))) for i in columns]
    polygon_vertices = vertices + [(0, cap), (n, cap)]
    accepted = sum(separate(k, evaluate, x, y) is None for x in columns for y in range(cap+1))
    baseline = (n+1)*(cap+1) - n*(n+1)*(2*n+1)//6
    assert baseline - accepted == sum(truth)
    for a in range(-1, 3*n+2):
        x = Fraction(a, 3)
        for b in range(-1, 2*cap+2):
            y = Fraction(b, 2)
            h = separate(k, evaluate, x, y)
            if h is not None:
                m, s, c = h
                assert m*x+s*y > c
                assert all(m*u+s*v <= c for u, v in polygon_vertices)
    return accepted, baseline, sum(truth)


if __name__ == "__main__":
    for mask in range(16):
        assert check(2, lambda z: bool((mask >> (int(z[0]) + 2*int(z[1]))) & 1))
    print("Checked all 16 two-variable truth tables.")
    print("Three-variable example (polygon, baseline, satisfying assignments):",
          check(3, lambda z: (z[0] or z[1]) and (not z[0] or z[2])))

"""Exact checks for the reflection ratio of triangular prisms and simplices."""

from fractions import Fraction as Q
from math import comb, isqrt


def side(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def interpolate(p, q, t):
    return tuple(x + t * (y - x) for x, y in zip(p, q))


def edges(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def clip(vertices, a, b):
    result = []
    for p, q in edges(vertices):
        u, v = side(a, b, p), side(a, b, q)
        if u >= 0:
            result.append(p)
        if (u < 0 < v) or (v < 0 < u):
            result.append(interpolate(p, q, u / (u - v)))
    return result


def area(vertices):
    return abs(sum(p[0] * q[1] - p[1] * q[0] for p, q in edges(vertices))) / 2


def sqrt_rational(x):
    root = Q(isqrt(x.numerator), isqrt(x.denominator))
    assert root * root == x
    return root


def check_prism():
    # Orthogonal physical coordinates are (x, sqrt(3)*y).
    # Areas and lengths are both reported in units of sqrt(3).
    tri = [(Q(2), Q(0)), (Q(-1), Q(1)), (Q(-1), Q(-1))]
    neg = [(-x, -y) for x, y in tri]
    core = tri
    for p, q in edges(neg):
        core = clip(core, p, q)
    assert len(core) == 6
    outside_area = area(tri) - area(core)
    interior_length, exterior_length = Q(0), Q(0)
    for p, q in edges(tri):
        lo, hi = Q(0), Q(1)
        for a, b in edges(neg):
            u, v = side(a, b, p), side(a, b, q)
            if u == v:
                assert u > 0  # no coincident or exterior parallel lines
            elif u < v:
                lo = max(lo, u / (u - v))
            else:
                hi = min(hi, u / (u - v))
        dx, dy = q[0] - p[0], q[1] - p[1]
        length = sqrt_rational((dx * dx + 3 * dy * dy) / 3)
        frac = max(0, hi - lo)
        interior_length += frac * length
        exterior_length += (1 - frac) * length
    assert (outside_area, interior_length, exterior_length) == (1, 2, 4)
    for k in range(1, 16):
        for t in (Q(1, 1000), Q(1, 4), Q(1), Q(5, 3)):
            minus = (2 * t) ** k * interior_length
            plus = (2 * t) ** k * exterior_length
            plus += 2 * k * (2 * t) ** (k - 1) * outside_area
            assert plus / minus == 2 + k / (2 * t)


def lattice_points(d, t):
    # Coefficient of z^((d+1)t) in (1 + ... + z^(2t))^d.
    total, width = (d + 1) * t, 2 * t + 1
    coeffs = [1] + [0] * total
    for _ in range(d):
        row, window = [], 0
        for j in range(total + 1):
            window += coeffs[j]
            if j >= width:
                window -= coeffs[j - width]
            row.append(window)
        coeffs = row
    return coeffs[-1]


def check_simplex(d):
    # The section {0<=x_i<=2, sum x_i=d+1} is a lattice polytope:
    # at a vertex all but at most one coordinate are fixed to 0 or 2.
    # Ehrhart's theorem makes its (d-1)st finite difference the normalized
    # lattice volume. The full facet has normalized volume (d+1)^(d-1).
    levels = [lattice_points(d, t) for t in range(d)]
    while len(levels) > 1:
        levels = [b - a for a, b in zip(levels, levels[1:])]
    via_facets = sum((-1) ** j * comb(d, j) * max(d + 1 - 2 * j, 0) ** (d - 1)
                     for j in range(d + 1))
    assert levels[0] == via_facets
    return Q((d + 1) ** (d - 1), via_facets) - 1


if __name__ == "__main__":
    check_prism()
    results = [check_simplex(d) for d in range(2, 41)]
    assert results[:3] == [2, 3, Q(102, 23)]
    print("Prism dimensions 3 through 17 and simplex dimensions 2 through 40 verified.")
    print("Simplex ratios for dimensions 2 through 8:", *results[:7])

"""Run exact and independent numerical regression checks against the tree solver."""

from fractions import Fraction
from itertools import combinations
import json
from math import cos, dist, pi, sin, sqrt
from pathlib import Path
from random import Random
import sys

import numpy as np
from scipy.optimize import linprog
import sympy as sp

from special_cases import ExactCost, line_cost, three_terminal, weighted_fermat

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import certify
from existing_sites import best_existing
from road import oregon, solve


def terminals(points, populations):
    return [dict(name=str(i), population=w, location=list(x))
            for i, (x, w) in enumerate(zip(points, populations))]


def assert_bracket(lower, upper, exact):
    exact_lower, exact_upper = exact.bounds()
    assert lower <= exact_lower <= exact_upper <= upper, (lower, upper, exact)


def assert_solution(points, masses, exact):
    reports = certify(solve(terminals(points, masses)))
    lower, upper = min(r[0] for r in reports), min(r[1] for r in reports)
    assert_bracket(lower, upper, exact)
    return float(upper - lower)


def line_cases():
    cases = [([9, -8], [5, 11]), ([20, -15, 2], [9, 4, 2]), ([7, 3, 3, -2], [2, 2, 11, 4]),
             ([4, 4, 4, 4], [2, 3, 7, 9]), ([17, -13, 1, 9, -20], [2, 19, 3, 5, 23])]
    for points, masses in cases:
        exact, order = line_cost(points, masses)
        assert tuple(points[i] for i in order) == tuple(sorted(points))
        coords = [(x,) for x in points]
        lo, hi, _ = best_existing(terminals(coords, masses))
        assert_bracket(lo, hi, exact)
        assert assert_solution(coords, masses, exact) < 1e-3
        exact2, _ = line_cost([-x + 120 for x in points], [22*w for w in masses])
        assert sp.simplify(exact.symbolic()-exact2.symbolic()) == 0
    line, _ = line_cost([0, 3, 10], [1, 1, 1])
    assert sp.simplify(line.symbolic() - 10*sp.sqrt(2)/3) == 0
    assert line_cost([7], [53])[0].bounds() == (0, 0)
    assert_solution([(x, -2*x, 3*x) for x in [0, 3, 10]], [1, 1, 1],
                    ExactCost(tuple(14*t for t in line.radicands)))


def fermat_cases():
    right = three_terminal([(0, 0), (1, 0), (0, 1)], [1, 1, 1])
    assert right.mode == "interior"
    assert sp.simplify(right.cost.symbolic()**2 - (4+2*sp.sqrt(3))/9) == 0
    x, y = right.junction()
    assert x == y == (3-sp.sqrt(3))/6
    mixed = three_terminal([(-1, 0), (1, 0), (0, 2)], [1, 1, 2])
    assert mixed.junction() == (0, sp.sqrt(2)/2)
    corner = three_terminal([(0, 0), (1, 0), (-2, 1)], [1, 1, 1])
    assert corner.mode == "corner" and corner.corner == 0
    boundary = three_terminal([(0, 0, 0), (1, 1, 0), (-1, 0, 1)], [1, 1, 1])
    assert boundary.mode == "corner" and boundary.corner == 0
    assert boundary.cost.symbolic() == sp.Rational(4, 3)
    duplicate = three_terminal([(2, -1), (2, -1), (2, 4)], [1, 1, 2])
    assert duplicate.mode == "coincident" and duplicate.junction() == (2, -1)
    assert duplicate.cost.symbolic() == sp.Rational(5, 2)
    dominant = weighted_fermat([(0, 0), (1, 0), (0, 1)], [9, 1, 1])
    assert dominant.mode == "corner" and dominant.cost.symbolic() == 2
    two = weighted_fermat([(0, 0), (0, 0), (0, 2)], [1, 1, 9])
    assert two.mode == "coincident" and two.junction() == (0, 2) and two.cost.symbolic() == 4
    same = three_terminal([(9, 9)]*3, [3, 7, 8])
    assert same.mode == "coincident" and same.cost.bounds() == (0, 0)

    cases = [(right, [1, 1, 1]), (mixed, [1, 1, 2]), (corner, [1, 1, 1]), (boundary, [1, 1, 1]),
             (duplicate, [1, 1, 2]), (same, [3, 7, 8])]
    rng = Random(98088)
    for _ in range(15):
        points = [(rng.randrange(-20, 21), rng.randrange(-20, 21)) for _ in range(3)]
        populations = [rng.randrange(1, 31) for _ in range(3)]
        cases.append((three_terminal(points, populations), populations))
    gaps = [assert_solution([tuple(map(int, p)) for p in result.points], masses, result.cost)
            for result, masses in cases]
    assert max(gaps) < 1e-3
    print(f"Three-terminal certificates verified: {len(cases)} cases, max gap {max(gaps):.3g} m")


def square_case():
    side = 1000
    square = [(0, 0), (side, 0), (0, side), (side, side)]
    reports = certify(solve(terminals(square, [1]*4)))
    separated = ExactCost((Fraction(side**2, 4), Fraction(side**2, 2)))
    diagonal = ExactCost((Fraction(3*side**2, 2),))
    assert len(reports) == 3
    for lower, upper, signature in reports:
        split, = (mask for mask in signature if mask.bit_count() == 2)
        assert_bracket(lower, upper, diagonal if split == 0b0110 else separated)
        assert upper-lower < Fraction(1, 100)
    expected = side*(sp.Rational(1, 2)+sp.sqrt(2)/2)
    assert sp.simplify(separated.symbolic()-expected) == 0


def polygonal_lp(points, masses, paired):
    """Independent convex approximation using a polygonal epigraph and linear program."""
    first, second = paired
    edges = [(4, i) for i in first] + [(5, j) for j in second] + [(4, 5)]
    p = np.array(points, dtype=float)
    total = sum(masses)
    split = [masses[j] for j in (*first, *second)] + [sum(masses[i] for i in first)]
    caps = [sqrt(m*(total-m))/total for m in split]
    objective = np.array([0.0]*4+caps)
    inequalities, limits = [], []
    for e, (a, b) in enumerate(edges):
        for k in range(96):
            angle = k*2*pi/96
            direction = np.array([cos(angle), sin(angle)])
            row = np.zeros(9)
            row[4+e] = -1
            rhs = 0.0
            for i, sgn in [(a, -1), (b, 1)]:
                if i < 4:
                    rhs -= sgn * float(direction @ p[i])
                else:
                    k0 = 2*(i-4)
                    row[k0:k0+2] = sgn*direction
            inequalities.append(row)
            limits.append(rhs)
    fit = linprog(objective, A_ub=inequalities, b_ub=limits,
                  bounds=[(None, None)]*4+[(0, None)]*5, method="highs")
    assert fit.success, fit.message
    layout = np.vstack((p, fit.x[:4].reshape(2, 2)))
    return fit.fun, sum(c*dist(layout[i], layout[j]) for c, (i, j) in zip(caps, edges))


def nonsymmetric_four_terminal():
    points, masses = [(5, 32), (-10, 2), (44, 16), (21, -8)], [10, 3, 2, 16]
    numeric = {}
    for first in combinations(range(4), 2):
        if 3 in first:
            continue
        second = tuple(i for i in range(4) if i not in first)
        numeric[sum(1<<i for i in first)] = polygonal_lp(points, masses, (first, second))
    reports = certify(solve(terminals(points, masses)))
    for lower, upper, signature in reports:
        split, = (mask for mask in signature if mask.bit_count() == 2)
        lo, hi = numeric[split]
        assert float(lower) <= hi+1e-8 and lo <= float(upper)+1e-8
        assert hi-lo < 0.02
    print("All three asymmetric four-terminal topologies cross-checked with a separate linear program")


def check_oregon_geometry():
    """Check input provenance within the bundle and the best witness's geometry."""
    source = Path(__file__).resolve().parents[1] / "oregon-certificate.json"
    data = json.loads(source.read_text(encoding="utf-8"))
    assert data["terminals"] == oregon()
    reports = certify(data)
    winner = min(range(len(reports)), key=lambda i: reports[i][1])
    lower = min(report[0] for report in reports)
    upper = reports[winner][1]
    runner_up_lower = min(report[0] for i, report in enumerate(reports) if i != winner)
    assert runner_up_lower - upper > 105
    sites_lo, sites_hi, _ = best_existing(data["terminals"])
    assert upper < sites_lo
    layout = data["candidates"][winner]
    points = [[10**6*x for x in t["location"]] for t in data["terminals"]]
    points.extend(layout["internal_micrometres"])

    def turn(a, b, c):
        return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

    def on_segment(a, b, c):
        return turn(a, b, c) == 0 and all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, c))

    edges = layout["tree"]
    assert len({tuple(p) for p in points}) == len(points)
    for (i, j), (k, l) in combinations(edges, 2):
        common = {i, j} & {k, l}
        if common:
            shared, = common
            outer_left, = {i, j} - common
            outer_right, = {k, l} - common
            a, b, c = points[shared], points[outer_left], points[outer_right]
            assert not on_segment(a, b, c) and not on_segment(a, c, b)
            continue
        a, b, c, d = (points[v] for v in (i, j, k, l))
        assert not (turn(a, b, c)*turn(a, b, d) < 0 and turn(c, d, a)*turn(c, d, b) < 0)
        assert not any((on_segment(a, b, c), on_segment(a, b, d), on_segment(c, d, a), on_segment(c, d, b)))
    shortest_edge = min(dist(points[i], points[j])/10**6 for i, j in edges)
    print(f"Oregon best witness is crossing-free, shortest edge {shortest_edge:.9f} m")
    print(f"Certified normalized savings: [{float(100*(1-upper/sites_lo)):.12f}%, "
          f"{float(100*(1-lower/sites_hi)):.12f}%]")


if __name__ == "__main__":
    line_cases()
    fermat_cases()
    square_case()
    nonsymmetric_four_terminal()
    check_oregon_geometry()
    print("All exact line, three-terminal and square oracles passed")

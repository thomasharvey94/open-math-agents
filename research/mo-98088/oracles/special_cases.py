"""Exact costs for line instances and weighted three-terminal Euclidean stars."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def difference(left, right):
    return tuple(a - b for a, b in zip(left, right))


def squared_length(vector):
    return dot(vector, vector)


def sqrt_bounds(value, scale):
    numer = value.numerator * scale**2
    denom = value.denominator
    floor = isqrt(numer // denom)
    ceiling = floor + (floor**2 * denom < numer)
    return Fraction(floor, scale), Fraction(ceiling, scale)


@dataclass(frozen=True)
class ExactCost:
    """Sum of square roots. A nonzero nested radicand contributes to the only term."""

    radicands: tuple[Fraction, ...]
    nested: Fraction = Fraction(0)

    def bounds(self, places=24):
        """Enclose the exact cost with rational endpoints."""
        scale = 10**places
        if self.nested:
            (base,) = self.radicands
            inner_lo, inner_hi = sqrt_bounds(self.nested, scale)
            return sqrt_bounds(base + inner_lo, scale)[0], sqrt_bounds(base + inner_hi, scale)[1]
        intervals = [sqrt_bounds(term, scale) for term in self.radicands]
        return (sum((lo for lo, _ in intervals), Fraction(0)),
                sum((hi for _, hi in intervals), Fraction(0)))

    def symbolic(self):
        from sympy import Rational, sqrt

        if self.nested:
            (base,) = self.radicands
            return sqrt(Rational(base) + sqrt(Rational(self.nested)))
        return sum(sqrt(Rational(term)) for term in self.radicands)


def line_cost(locations, populations):
    """Exact global normalized cost and optimal path order for any positive populations."""
    points = tuple(map(Fraction, locations))
    masses = tuple(map(Fraction, populations))
    if not points or len(points) != len(masses) or any(mass <= 0 for mass in masses):
        raise ValueError("expected one positive population per location")
    order = tuple(sorted(range(len(points)), key=points.__getitem__))
    total = sum(masses)
    prefix = Fraction(0)
    radicands = []
    for i, j in zip(order, order[1:]):
        prefix += masses[i]
        gap = points[j] - points[i]
        radicands.append(gap**2 * prefix * (total - prefix) / total**2)
    return ExactCost(tuple(radicands)), order


def corner_is_optimal(ai2, aj2, ak2, left, right):
    """Sign-safe squared version of the subgradient condition at a distinct site."""
    product = dot(left, right)
    target = ai2 - aj2 - ak2
    if product <= 0 <= target:
        return True
    if target < 0 <= product:
        return False
    left_sq = 4 * aj2 * ak2 * product**2
    right_sq = target**2 * squared_length(left) * squared_length(right)
    return left_sq <= right_sq if product > 0 else left_sq >= right_sq


def sum_roots_at_least(a, b, c):
    """Return sqrt(a) + sqrt(b) ≥ sqrt(c) using rational arithmetic."""
    gap = c - a - b
    return gap <= 0 or 4*a*b >= gap**2


@dataclass(frozen=True)
class FermatResult:
    cost: ExactCost
    mode: str
    corner: int | None
    points: tuple[tuple[Fraction, ...], ...]
    squared_weights: tuple[Fraction, ...]

    def junction(self):
        """Return an exact algebraic minimizer, using SymPy only for reconstruction."""
        if self.corner is not None:
            return self.points[self.corner]

        from sympy import Rational, simplify, sqrt

        a, b, c = self.squared_weights
        c01, c02, c12 = (a+b-c)/2, (a+c-b)/2, (b+c-a)/2
        u = difference(self.points[1], self.points[0])
        v = difference(self.points[2], self.points[0])
        uu, uv, vv = dot(u, u), dot(u, v), dot(v, v)
        ratio = sqrt(Rational((a*b-c01**2) / (uu*vv-uv**2)))
        g1 = tuple(2*(c01*x+c12*(x-y) + ratio*(vv*x-uv*y)) for x, y in zip(u, v))
        g2 = tuple(2*(c02*y+c12*(y-x) + ratio*(uu*y-uv*x)) for x, y in zip(u, v))
        d = difference(self.points[1], self.points[2])
        g11, g12, g22 = dot(g1, g1), dot(g1, g2), dot(g2, g2)
        t = (dot(d, g1)*g22-dot(d, g2)*g12) / (g11*g22-g12**2)
        return tuple(simplify(x-t*g) for x, g in zip(self.points[1], g1))


def weighted_fermat(points, squared_weights):
    """Minimize Σ_i sqrt(squared_weights[i]) * distance(x, points[i]) for three sites."""
    points = tuple(tuple(map(Fraction, point)) for point in points)
    weights = tuple(map(Fraction, squared_weights))
    if len(points) != 3 or len(weights) != 3 or not points[0] or any(
        len(point) != len(points[0]) for point in points
    ) or any(weight <= 0 for weight in weights):
        raise ValueError("expected three equal-dimension points with positive squared weights")

    def collapsed(i, mode):
        radicands = tuple(weight * squared_length(difference(points[i], point))
                          for weight, point in zip(weights, points))
        return FermatResult(ExactCost(radicands), mode, i, points, weights)

    if points[0] == points[1] == points[2]:
        return collapsed(0, "coincident")
    for i, j, k in [(0, 1, 2), (0, 2, 1), (1, 2, 0)]:
        if points[i] == points[j]:
            use_pair = sum_roots_at_least(weights[i], weights[j], weights[k])
            return collapsed(i if use_pair else k, "coincident")

    for i, j, k in [(0, 1, 2), (1, 0, 2), (2, 0, 1)]:
        if corner_is_optimal(weights[i], weights[j], weights[k],
                             difference(points[j], points[i]), difference(points[k], points[i])):
            return collapsed(i, "corner")

    a, b, c = weights
    c01, c02, c12 = (a+b-c)/2, (a+c-b)/2, (b+c-a)/2
    u, v = difference(points[1], points[0]), difference(points[2], points[0])
    uu, uv, vv = dot(u, u), dot(u, v), dot(v, v)
    area4 = uu*vv-uv**2
    force_det_sq = a*b-c01**2
    if area4 <= 0 or force_det_sq <= 0:
        raise ArithmeticError("a degenerate three-site optimum should occur at a corner")
    base = c01*uu+c02*vv+c12*squared_length(difference(u, v))
    return FermatResult(ExactCost((base,), 4*area4*force_det_sq), "interior", None, points, weights)


def three_terminal(points, populations):
    """Exact normalized road cost when precisely three terminal labels are present."""
    masses = tuple(map(Fraction, populations))
    if len(masses) != 3 or any(mass <= 0 for mass in masses):
        raise ValueError("expected three positive populations")
    total = sum(masses)
    return weighted_fermat(points, [mass*(total-mass)/total**2 for mass in masses])

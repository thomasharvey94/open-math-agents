"""Certified empty-window probability for a homogeneous Poisson process."""
from fractions import Fraction
from math import factorial


def exp_minus_bounds(x, tolerance):
    """Enclose exp(-x) by inverting positive partial sums for exp(x)."""
    term = partial = Fraction(1)
    k = 0
    while True:
        first_omitted = term * x / (k + 1)
        if x < k + 2:
            tail = first_omitted / (1 - x / (k + 2))
            lo, hi = 1 / (partial + tail), 1 / partial
            if hi - lo <= tolerance:
                return lo, hi
        term = first_omitted
        partial += term
        k += 1


def empty_probability(rate, horizon, width, tolerance=Fraction(1,10**12)):
    """Return rigorous rational endpoints, including at exact horizon multiples."""
    rate, horizon, width, tolerance = map(Fraction, (rate, horizon, width, tolerance))
    if rate < 0 or horizon < 0 or width <= 0 or not 0 < tolerance < 1:
        raise ValueError("Require rate and horizon >= 0, width > 0 and tolerance in (0,1)")
    if width > horizon:
        return Fraction(0), Fraction(0)
    if rate == 0:
        return Fraction(1), Fraction(1)
    coefficients = []
    for j in range(1, horizon // width + 1):
        a = rate * (horizon - j*width)
        coefficients.append(a**j / factorial(j) + a**(j-1) / factorial(j-1))
    # For y in [0,1], the slope of y^j is at most j. Bound all errors
    # before summing the alternating terms, even when cancellation is severe.
    slope_bound = sum(j*c for j, c in enumerate(coefficients, 1))
    ylo, yhi = exp_minus_bounds(rate*width, tolerance/slope_bound)
    lower = upper = Fraction(0)
    for j, c in enumerate(coefficients, 1):
        if j % 2:
            lower += c*ylo**j
            upper += c*yhi**j
        else:
            lower -= c*yhi**j
            upper -= c*ylo**j
    return max(Fraction(0), lower), min(Fraction(1), upper)

"""Certified probability of an exact count in any window when T <= 2*tau.

All interval endpoints and inputs are rational. Conditional on the total
count, the reflection calculation is exact. No library exp() is needed.
"""
from fractions import Fraction
from math import comb


def hit_words(k, target):
    """Binary words of length k whose moving count visits target."""
    if not 0 <= target <= k:
        return 0
    edge = min(target, k - target)
    return 2 * sum(comb(k, a) for a in range(edge)) + (k - 2 * edge + 1) * comb(k, edge)


def probability(rate, horizon, width, target, tolerance=Fraction(1, 10**12)):
    """Return rational lower and upper bounds and the last total count used."""
    rate, horizon, width, tolerance = map(Fraction, (rate, horizon, width, tolerance))
    if rate < 0 or horizon < 0 or width <= 0 or not 0 < tolerance < 1:
        raise ValueError("Require rate and horizon >= 0, width > 0 and tolerance in (0,1)")
    if type(target) is not int or target < 0:
        raise ValueError("Target must be a nonnegative integer")
    if width > horizon:
        return Fraction(0), Fraction(0), 0
    if horizon > 2 * width:
        raise ValueError("Use the general evaluator for horizons longer than two windows")
    mean = rate * horizon
    core = (2 * width - horizon) / horizon
    fringe = (horizon - width) / horizon  # probability of each of the two fringe labels
    total_weight = hit_weight = Fraction(0)
    weight = Fraction(1)
    total = 0
    while True:
        hit = sum(comb(total, m) * core**m * fringe**(total-m) * hit_words(total-m, target-m)
                  for m in range(min(target, total) + 1))
        total_weight += weight
        hit_weight += weight * hit
        next_weight = weight * mean / (total + 1)
        if total + 2 > mean:
            tail = next_weight / (1 - mean / (total + 2))
            denom = total_weight + tail
            if tail <= tolerance * denom:
                return hit_weight / denom, (hit_weight + tail) / denom, total
        weight = next_weight
        total += 1


if __name__ == "__main__":
    import argparse
    from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext

    p = argparse.ArgumentParser(description=__doc__)
    for field in ("rate", "horizon", "width"):
        p.add_argument(field, type=Fraction)
    p.add_argument("target", type=int)
    p.add_argument("--tolerance", type=Fraction, default=Fraction(1, 10**12))
    args = p.parse_args()
    lower, upper, count = probability(**vars(args))
    with localcontext() as ctx:
        ctx.prec = 25
        ctx.rounding = ROUND_FLOOR
        lo = Decimal(lower.numerator) / Decimal(lower.denominator)
        ctx.rounding = ROUND_CEILING
        hi = Decimal(upper.numerator) / Decimal(upper.denominator)
    print(f"Probability in [{lo}, {hi}]; total counts through {count}")

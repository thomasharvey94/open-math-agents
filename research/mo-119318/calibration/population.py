"""Plan a future independent calibration sample for preordered detector bins."""
from fractions import Fraction
from math import comb


def binomial_lower(sample, allowance, rate):
    """Exact probability of at most allowance failures at the boundary rate."""
    if sample < 1 or not 0 < rate < 1 or not 0 <= allowance <= sample:
        raise ValueError("invalid sample size, allowance, or rate")
    p = Fraction(rate)
    a, b = p.numerator, p.denominator
    return Fraction(sum(comb(sample, j) * a**j * (b-a)**(sample-j)
                        for j in range(allowance+1)), b**sample)


def minimum_sample(allowance, rate, family_size, family_error):
    """Minimum samples per comparison for a prespecified Bonferroni design."""
    if allowance < 0 or family_size < 1 or not 0 < family_error < 1:
        raise ValueError("invalid family design")
    delta = Fraction(family_error) / family_size
    lower = allowance
    upper = max(allowance + 1, 1)
    while binomial_lower(upper, allowance, rate) > delta:
        lower, upper = upper, 2 * upper
    while upper - lower > 1:
        middle = (upper + lower) // 2
        if binomial_lower(middle, allowance, rate) <= delta:
            upper = middle
        else:
            lower = middle
    return upper


if __name__ == "__main__":
    from itertools import product
    rate = error = Fraction(1, 20)
    # Independent enumeration at a non-symmetric boundary rate.
    for n in range(1, 9):
        exact = [Fraction(0)] * (n+1)
        for sequence in product((0, 1), repeat=n):
            k = sum(sequence)
            exact[k] += rate**k * (1-rate)**(n-k)
        for r in range(n+1):
            assert binomial_lower(n,r,rate) == sum(exact[:r+1])
    for families in [1, 10, 90]:
        for r in [0, 1, 3, 6]:
            n = minimum_sample(r, rate, families, error)
            assert binomial_lower(n,r,rate) <= error/families
            assert binomial_lower(n-1,r,rate) > error/families
            print(f"{families:2} comparisons, {r} allowed: {n} samples per comparison")
    assert binomial_lower(405, 9, rate) <= error/10 < binomial_lower(405, 10, rate)
    print("405 independent samples per status, 10 statuses: allow 9 calibration calls")

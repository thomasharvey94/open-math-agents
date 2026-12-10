"""Exact finite-sample mode-angle probabilities for a two-channel calibration model."""

from fractions import Fraction
from math import asin, comb, erf, sqrt


def outcome_checks(n, k, tolerance):
    """There are k positive sign products; no floating-point decisions are made."""
    r = Fraction(2 * k - n, n)
    a = tolerance
    assert 0 < a < Fraction(1, 2)
    discriminant = 9 + 16 * r**2
    actual_pass = 9 >= (1 - 2 * a**2) ** 2 * discriminant
    guaranteed = 2 * (1 - a**2) * abs(r) <= 3 * a
    assert not guaranteed or actual_pass
    return actual_pass, guaranteed


def probabilities(n, tolerance):
    passed = certified = 0
    for k in range(n + 1):
        actual, bound = outcome_checks(n, k, tolerance)
        multiplicity = comb(n, k)
        passed += multiplicity * actual
        certified += multiplicity * bound
    return Fraction(passed, 2**n), Fraction(certified, 2**n)


if __name__ == "__main__":
    tolerance = Fraction(1, 10)
    for independent in (16, 32, 64, 92, 128, 256):
        passed, certified = probabilities(independent, tolerance)
        angle_sigma = 2 / (3 * sqrt(independent))
        asymptotic = erf(asin(float(tolerance)) / (sqrt(2) * angle_sigma))
        print(independent, f"actual {float(passed):.8f}",
              f"certified {float(certified):.8f}", f"asymptotic {asymptotic:.8f}")
    assert probabilities(16, tolerance)[0] == Fraction(17875, 32768)
    assert probabilities(256, tolerance)[0] > Fraction(98, 100)
    assert probabilities(92, tolerance)[0] - probabilities(92, tolerance)[1] == (
        Fraction(2 * comb(92, 53), 2**92)
    )

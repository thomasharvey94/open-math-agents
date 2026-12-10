"""Exact rational enclosures for the thermal reconstruction example."""
from fractions import Fraction as F
from math import factorial


def exp_minus(x, degree=100):
    """For x >= 0, enclose exp(-x) by an inverse Taylor sum plus geometric tail."""
    assert 0 <= x < degree + 2
    terms = [x**j / factorial(j) for j in range(degree + 2)]
    lower = sum(terms[:-1])
    upper = lower + terms[-1] / (1 - x / (degree + 2))
    return 1 / upper, 1 / lower


def gain(wavenumber, length, start, stop):
    rate = F(2 * wavenumber**2)
    lo1, hi1 = exp_minus(rate * (length - stop))
    lo2, hi2 = exp_minus(rate * (length - start))
    assert 0 < lo1 - hi2
    return rate / (hi1 - lo2), rate / (lo1 - hi2)


def test():
    length = F(1, 10)
    for name, a, b, supported in [
        ("full interval", F(0), length, 7),
        ("middle half", length / 4, 3 * length / 4, 4),
    ]:
        for k in [supported, supported + 1]:
            lo, hi = gain(k, length, a, b)
            assert (hi < 100) if k == supported else (100 < lo)
            assert hi - lo < F(1, 10**12)
            print(f"{name}, k={k}: squared gain {float((lo+hi)/2):.8f}")


if __name__ == "__main__":
    test()

"""Independent exact enumeration of the two local-inspection estimators."""

from fractions import Fraction
from math import ceil


def exact_outcomes(n, survival):
    probabilities = [survival(i) for i in range(1, n + 1)] + [Fraction(0)]
    assert probabilities[0] == 1
    score = Fraction(0)
    mass = mean = second = inspections = Fraction(0)
    for i, (p, next_p) in enumerate(zip(probabilities, probabilities[1:]), 1):
        assert p > 0 and p >= next_p
        score += 1 / p
        chance = p - next_p
        mass += chance
        mean += chance * score
        second += chance * score**2
        inspections += chance * i
    assert mass == 1 and mean == n
    return inspections, second - mean**2


def fair(i):
    return Fraction(1, 2 ** (i - 1))


def polynomial(i):
    return Fraction(1, i * (i - 1)) if i > 1 else Fraction(1)


if __name__ == "__main__":
    print("vertices | fair work, variance, repeats | alternative work, variance, repeats")
    for n in range(1, 81):
        w0, v0 = exact_outcomes(n, fair)
        w1, v1 = exact_outcomes(n, polynomial)
        assert w0 == 2 - Fraction(1, 2 ** (n - 1))
        assert w1 == 2 - Fraction(1, n)
        assert v0 == 3 * 2**n - n**2 - 2 * n - 3
        assert v1 == Fraction((n - 1) * (n**3 + n**2 - 6 * n + 6), 6)
        assert (w1 < w0) == (n >= 3)
        assert (v1 < v0) == (n >= 8)
        if n in (3, 8, 10, 20, 50):
            print(n, float(w0), v0, ceil(100 * v0 / n**2),
                  float(w1), v1, ceil(100 * v1 / n**2))

"""Conditional scan oracles from uniform spacings."""

from fractions import Fraction
from math import comb
from pathlib import Path
import sys


def all_arrivals_in_window(fraction: Fraction, count: int) -> Fraction:
    """P(hit count | K=count), for 0 < fraction <= 1 and count >= 1."""
    return count * fraction ** (count - 1) - (count - 1) * fraction ** count


def all_but_one_in_window(fraction: Fraction, count: int) -> Fraction:
    """P(hit count | K=count+1), for 0 < fraction <= 1/2 and count >= 2."""
    return (
        count * (count + 1) * fraction ** (count - 1) * (1 - fraction) ** 2
        + 2 * fraction ** (count + 1)
    )


def one_in_window_even_total(fraction: Fraction, half_total: int) -> Fraction:
    """P(hit 1 | K=2m), for 0 < fraction <= 1/m and m >= 1."""
    catalan = comb(2 * half_total, half_total) // (half_total + 1)
    deficit = max(Fraction(0), (half_total + 1) * fraction - 1)
    return 1 - catalan * deficit ** (2 * half_total)


def run() -> None:
    general = Path(__file__).resolve().parents[1] / "general"
    sys.path.insert(0, str(general))
    from poisson_scan import conditional_hit_probability

    checked = 0
    for x in map(Fraction, ("1", "4/5", "2/3", "1/2", "4/9", "1/4", "1/7")):
        for count in range(1, 8):
            expected = all_arrivals_in_window(x, count)
            observed = conditional_hit_probability(1, x, count, count)
            assert observed == expected, (x, count, count, observed, expected)
            checked += 1
            if x <= Fraction(1, 2) and count >= 2:
                expected = all_but_one_in_window(x, count)
                observed = conditional_hit_probability(1, x, count, count + 1)
                assert observed == expected, (x, count, count + 1, observed, expected)
                checked += 1
    x = Fraction(1, 16)
    for count in (2, 3):
        expected = all_but_one_in_window(x, count)
        observed = conditional_hit_probability(1, x, count, count + 1)
        assert observed == expected, (x, count, count + 1, observed, expected)
        checked += 1
    for m in range(1, 9):
        for horizon in (Fraction(m), Fraction(m) + Fraction(1, 3),
                        Fraction(m + 1), Fraction(m + 1) + Fraction(2, 5)):
            expected = one_in_window_even_total(1 / horizon, m)
            observed = conditional_hit_probability(horizon, 1, 1, 2 * m)
            assert observed == expected, (horizon, 1, 2 * m, observed, expected)
            checked += 1
    print(f"{checked} exact nonzero-target checks passed.")


if __name__ == "__main__":
    run()

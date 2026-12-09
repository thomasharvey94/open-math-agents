from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import factorial
import unittest

from poisson_scan import conditional_hit_probability, scan_probability_bounds


def exhaustive_phase_words(horizon, window, arrivals):
    """Count tiny cases by enumerating strip labels and directly scanning windows."""
    full_strips = horizon // window
    remainder = horizon - full_strips * window
    hit = [Fraction(0)] * (arrivals + 1)
    for early in range(arrivals + 1):
        late = arrivals - early
        if early and not remainder:
            continue
        volume = remainder**early * (window - remainder)**late / (
            factorial(early) * factorial(late)
        )
        for prefix in product(range(full_strips + 1), repeat=early):
            for suffix in product(range(full_strips), repeat=late):
                word = prefix + suffix
                totals = [word.count(j) for j in range(full_strips + 1)]
                counts = [0] * len(totals)
                seen = set()
                for step in range(arrivals + 1):
                    active = full_strips if remainder and step <= early else full_strips - 1
                    seen.update(totals[j] - counts[j] + counts[j + 1] for j in range(active))
                    if step < arrivals:
                        counts[word[step]] += 1
                for count in seen:
                    hit[count] += volume
    return [value * factorial(arrivals) / horizon**arrivals for value in hit]


class ScanProbabilityTests(unittest.TestCase):
    def test_window_longer_than_horizon(self):
        self.assertEqual(conditional_hit_probability(1, 2, 0, 0), 0)
        for count in (0, 3):
            bounds = scan_probability_bounds(1, 2, 2, count)
            self.assertEqual((bounds.lower, bounds.upper), (0, 0))

    def test_single_window(self):
        self.assertEqual(conditional_hit_probability(2, 2, 3, 3), 1)
        self.assertEqual(conditional_hit_probability(2, 2, 2, 3), 0)
        with localcontext() as context:
            context.prec = 70
            for count in (0, 2, 20, 300):
                bounds = scan_probability_bounds("3/2", "3/2", "2/3", count)
                expected = Fraction((-Decimal(1)).exp() / factorial(count))
                self.assertLessEqual(bounds.lower, expected)
                self.assertLessEqual(expected, bounds.upper)
                self.assertLessEqual(bounds.upper - bounds.lower, Fraction("1e-12"))

    def test_zero_rate(self):
        self.assertEqual(scan_probability_bounds(2, 1, 0, 0).lower, 1)
        self.assertEqual(scan_probability_bounds(2, 1, 0, 1).upper, 0)

    def test_empty_window(self):
        self.assertEqual(conditional_hit_probability("3/2", 1, 0, 1), Fraction(2, 3))
        self.assertEqual(conditional_hit_probability("5/2", 1, 0, 2), Fraction(24, 25))
        bounds = scan_probability_bounds("3/2", 1, "2/3", 0)
        with localcontext() as context:
            context.prec = 70
            expected = Fraction(Decimal(4) / 3 * (-Decimal(2) / 3).exp())
        self.assertLessEqual(bounds.lower, expected)
        self.assertLessEqual(expected, bounds.upper)

    def test_small_arrival_geometry(self):
        for horizon in map(Fraction, ("1.1", "1.75", "2", "2.5", "4", "4.25")):
            window = Fraction(1)
            with self.subTest(horizon=horizon):
                self.assertEqual(
                    conditional_hit_probability(horizon, window, 2, 2),
                    1 - (1 - window / horizon)**2,
                )
                self.assertEqual(
                    conditional_hit_probability(horizon, window, 2, 3),
                    1 - max(0, 1 - 2 * window / horizon)**3 - max(0, 2 * window / horizon - 1)**3,
                )

    def test_word_enumeration_at_integer_and_fractional_horizons(self):
        cases = [(Fraction(5, 4), Fraction(1)), (Fraction(2), Fraction(1)),
                 (Fraction(11, 6), Fraction(2, 3)), (Fraction(3), Fraction(1)),
                 (Fraction(10, 3), Fraction(1))]
        for horizon, window in cases:
            for arrivals in range(6):
                expected = exhaustive_phase_words(horizon, window, arrivals)
                for count, probability in enumerate(expected):
                    with self.subTest(horizon=horizon, window=window, arrivals=arrivals, count=count):
                        self.assertEqual(
                            conditional_hit_probability(horizon, window, count, arrivals), probability,
                        )

    def test_rational_enclosure_and_time_rescaling(self):
        fine = scan_probability_bounds("5/2", "1", "6/5", 2, "1e-12")
        coarse = scan_probability_bounds("5/2", "1", "6/5", 2, "1e-6")
        self.assertLessEqual(coarse.lower, fine.lower)
        self.assertLessEqual(fine.upper, coarse.upper)
        self.assertLessEqual(fine.upper - fine.lower, Fraction("1e-12"))
        self.assertEqual(fine, scan_probability_bounds(5, 2, "3/5", 2, "1e-12"))

    def test_invalid_arguments(self):
        for args in ((0, 1, 1, 1), (1, 0, 1, 1), (1, 1, -1, 1), (1, 1, 1, -1)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                scan_probability_bounds(*args)


if __name__ == "__main__":
    unittest.main()

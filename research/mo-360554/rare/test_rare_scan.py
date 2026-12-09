from fractions import Fraction
import unittest
from unittest.mock import patch

from general.poisson_scan import ProbabilityBounds, scan_probability_bounds
from rare.rare_scan import rare_scan_bounds


def no_adjacent_successes(full, partial):
    probability = Fraction(1, 5)
    ending_zero, ending_one = 1 - probability, probability
    for _ in range(full):
        ending_zero, ending_one = (
            (ending_zero + ending_one) * (1 - probability), ending_zero * probability,
        )
    partial_hit = ending_one * probability / 3 if partial else 0
    return ending_zero + ending_one - partial_hit


class RareScanTests(unittest.TestCase):
    def test_short_or_unavailable_window(self):
        for horizon in ("1/2", 1, "5/4", 3):
            with self.subTest(horizon=horizon):
                rare = rare_scan_bounds(horizon, 1, "1/2", 3)
                exact = scan_probability_bounds(horizon, 1, "1/2", 3, "1e-14")
                self.assertEqual((rare.lower, rare.upper), (exact.lower, exact.upper))

    def test_zero_rate(self):
        self.assertEqual(rare_scan_bounds(15, 1, 0, 0).lower, 1)
        self.assertEqual(rare_scan_bounds(15, 1, 0, 1).upper, 0)
        self.assertEqual(rare_scan_bounds("1/2", 1, 0, 0).upper, 0)

    def test_certain_block_hit(self):
        with patch("rare.rare_scan.scan_probability_bounds", return_value=ProbabilityBounds(1, 1, None)):
            bounds = rare_scan_bounds(5, 1, 1, 0, rank=2)
        self.assertEqual((bounds.lower, bounds.upper), (1, 1))

    def test_grid_rounding_can_make_block_hit_upper_bound_one(self):
        bounds = rare_scan_bounds("7/2", 1, 1, 0, rank=2, grid_places=0)
        exact = scan_probability_bounds("7/2", 1, 1, 0)
        self.assertLessEqual(bounds.lower, exact.lower)
        self.assertGreaterEqual(bounds.upper, exact.upper)

    def test_contains_direct_determinant_bounds(self):
        cases = [("7/2", "1/3", 3), (4, "1/2", 4), ("17/4", "1/2", 4),
                 (5, "1/2", 5), ("13/4", 1, 0)]
        for horizon, rate, count in cases:
            with self.subTest(horizon=horizon, rate=rate, count=count):
                bounds = rare_scan_bounds(horizon, 1, rate, count, rank=2)
                exact = scan_probability_bounds(horizon, 1, rate, count)
                self.assertLessEqual(bounds.lower, exact.lower)
                self.assertGreaterEqual(bounds.upper, exact.upper)

    def test_full_and_partial_recurrences_on_independent_bits(self):
        def local_miss_as_hit_bounds(horizon, *_args):
            full, remainder = divmod(horizon - 1, 1)
            hit = 1 - no_adjacent_successes(full, bool(remainder))
            return ProbabilityBounds(hit, hit, None)

        with patch("rare.rare_scan.scan_probability_bounds", side_effect=local_miss_as_hit_bounds):
            for full in range(2, 10):
                for rank in range(1, 4):
                    for partial in (False, True):
                        horizon = full + 1 + (Fraction(1, 2) if partial else 0)
                        exact = 1 - no_adjacent_successes(full, partial)
                        bounds = rare_scan_bounds(horizon, 1, 1, 1, rank, grid_places=10)
                        with self.subTest(full=full, rank=rank, partial=partial):
                            self.assertLessEqual(bounds.lower, exact)
                            self.assertLessEqual(exact, bounds.upper)

    def test_rare_event_example(self):
        bounds = rare_scan_bounds("33/4", "1/2", 8, 15, rank=3)
        self.assertEqual((bounds.full_slabs, bounds.retained_runs), (15, 3))
        self.assertGreater(bounds.lower, Fraction("0.0025857"))
        self.assertLess(bounds.upper, Fraction("0.0025862"))
        self.assertLess(bounds.upper - bounds.lower, Fraction("0.0000005"))


if __name__ == "__main__":
    unittest.main()

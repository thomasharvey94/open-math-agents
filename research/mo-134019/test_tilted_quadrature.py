import unittest
from math import inf, log

import numpy as np

from tilted_quadrature import Estimate, choose_center, evaluate, from_center, rank_one_reference, singular_example


class TiltedQuadratureTests(unittest.TestCase):
    def test_rank_zero_reduces_to_exact_product_integral(self):
        factor = np.zeros((0, 3))
        b = np.array([0.0, 0.5, -0.5])
        tilt = choose_center(factor, b)
        result = evaluate(tilt, 64, 0.95, np.random.default_rng(123))
        self.assertEqual(result.mean_weight, 1)
        self.assertAlmostEqual(tilt.log_scale, log(2 * (2 / 0.75)**2))

    def test_rank_one_120_dimensional_reference(self):
        factor, b, center = singular_example(120)
        self.assertGreater(np.max(np.abs(b)), 1)
        tilt = choose_center(factor, b)
        given = from_center(factor, b, center)
        np.testing.assert_allclose(tilt.residual, given.residual, rtol=1e-10, atol=1e-10)
        reference, numerical_error = rank_one_reference(tilt)
        self.assertLess(numerical_error, 1e-10)
        result = evaluate(tilt, 80_000, 0.95, np.random.default_rng(134139))
        low, high = result.weight_interval
        self.assertLess(low, reference)
        self.assertLess(reference, high)
        self.assertAlmostEqual(result.log_scale + log(reference), 238.159326, places=6)

    def test_rejects_border_and_outside_tilts(self):
        factor = np.array([[1.0, 0.0]])
        for b in ([0.1, 1.0], [0.1, -1.01]):
            with self.subTest(b=b), self.assertRaisesRegex(ValueError, "strict"):
                choose_center(factor, np.asarray(b))

    def test_confidence_interval_uses_absolute_when_zero_is_possible(self):
        result = Estimate(0.001, 0.003, 4)
        self.assertEqual(result.weight_interval, (0, 0.004))
        self.assertEqual(result.relative_radius, inf)
        self.assertEqual(result.log_interval[0], -inf)
        self.assertAlmostEqual(result.log_interval[1], 4 + log(0.004))


if __name__ == "__main__":
    unittest.main()

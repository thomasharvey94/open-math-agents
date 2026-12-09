from math import fsum, sqrt
import unittest

from face_noise import (
    Face,
    conservative_increment,
    conservative_milstein,
    exact_two_face_moments,
    face_mixed_coefficient,
    pointwise_milstein,
)


class FaceNoiseTests(unittest.TestCase):
    def test_all_centered_sign_draws_have_the_weighted_laplacian_covariance(self):
        mean, covariance = exact_two_face_moments()
        self.assertEqual(mean, [0, 0, 0])
        self.assertEqual(covariance, [[4, -4, 0], [-4, 13, -9], [0, -9, 9]])
        self.assertEqual([sum(row) for row in covariance], [0, 0, 0])

    def test_adjacent_face_derivative_and_mass_conservation(self):
        x = [0.5, 0.5, 0.5]
        faces = [Face(0, 1), Face(1, 2)]
        e, f = faces
        self.assertEqual(face_mixed_coefficient(x, e, e), 0)
        self.assertEqual(face_mixed_coefficient(x, f, f), 0)
        self.assertEqual(conservative_milstein(x, faces, {(1, 0): 2}), [1, -1, 0])
        self.assertEqual(conservative_milstein(x, faces, {(0, 1): 2}), [0, -1, 1])
        self.assertEqual(fsum(conservative_milstein(x, faces, {(1, 0): 2, (0, 1): -0.5})), 0)

        step = 1e-5
        forward = conservative_increment(x, faces, [0, step])
        x_plus = [a + b for a, b in zip(x, forward, strict=True)]
        x_minus = [a - b for a, b in zip(x, forward, strict=True)]
        numerical = (sqrt(e.variance(x_plus)) - sqrt(e.variance(x_minus))) / (2 * step)
        self.assertAlmostEqual(numerical, face_mixed_coefficient(x, e, f), places=9)

    def test_positive_and_negative_euler_steps_use_the_same_conserved_flux(self):
        x = [0.05, 0.95]
        faces = [Face(0, 1)]
        small = conservative_increment(x, faces, [0.02])
        self.assertTrue(all(a + b > 0 for a, b in zip(x, small, strict=True)))
        large = conservative_increment(x, faces, [0.2])
        self.assertAlmostEqual(x[0] + large[0], -0.15)
        self.assertAlmostEqual(fsum([x[0] + large[0], x[1] + large[1]]), 1)
        self.assertEqual(conservative_milstein(x, faces, {(0, 0): 100}), [0, 0])

    def test_pointwise_milstein_uses_actual_driver_variance(self):
        self.assertEqual(pointwise_milstein(0.5, 2, 0.125), 0)
        self.assertEqual(pointwise_milstein(0.5, 2, 0.25), -0.0625)
        x, z, dt = 0.01, -0.2, 0.02
        estimate = x + sqrt(x) * z + pointwise_milstein(z, 2, dt)
        self.assertAlmostEqual(estimate, -0.01)


if __name__ == "__main__":
    unittest.main()

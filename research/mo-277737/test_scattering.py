import unittest

import mpmath as mp

from scattering import analytic_phase, format_enclosure, shoot


class ScatteringTests(unittest.TestCase):
    def test_contains_analytic_reference_at_four_frequencies(self):
        for k in ("0.05", "0.2", "1", "5"):
            with self.subTest(k=k), mp.workdps(65):
                shot = shoot(k)
                enclosure = shot.phase_at_infinity
                reference = analytic_phase(k)
                self.assertLessEqual(mp.mpf(enclosure.a), reference)
                self.assertLessEqual(reference, mp.mpf(enclosure.b))
                components = shot.origin_width_bound + shot.discretization_width_bound + shot.tail_width_bound
                self.assertLessEqual(mp.mpf(enclosure.b - enclosure.a), mp.mpf(components.b))

    def test_refinement_reduces_width(self):
        coarse = shoot("1")
        refined = shoot("1", max_step="0.004")
        self.assertLess(refined.phase_at_infinity.delta.b, coarse.phase_at_infinity.delta.a)
        with mp.workdps(65):
            self.assertLessEqual(mp.mpf(refined.phase_at_infinity.a), analytic_phase("1"))
            self.assertLessEqual(analytic_phase("1"), mp.mpf(refined.phase_at_infinity.b))

    def test_display_rounds_outwards(self):
        enclosure = mp.iv.mpf(["-0.143", "-0.121"])
        self.assertEqual(format_enclosure(enclosure, 2), "[-0.15, -0.12]")

    def test_rejects_nonpositive_or_uncontrolled_start(self):
        with self.assertRaises(ValueError):
            shoot("0")
        with self.assertRaises(ValueError):
            shoot("10", start="0.5")


if __name__ == "__main__":
    unittest.main()

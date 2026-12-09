import itertools
from fractions import Fraction
import unittest
import mpmath as mp

from envelope import clip, density, empirical, equal_magnitude_witness, norris, sharp_loss, threshold


class DistortionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        mp.mp.dps = 55

    def test_unequal_limits_against_positive_quadrature(self):
        for sx,sy,tx,ty in [(1,1,0,0),(2,5,1,4),(2,1,4,1),
                            (1,2,3,100),(1,1,5,5),(1,3,mp.inf,6)]:
            a, b = sorted((mp.mpf(tx)/sx, mp.mpf(ty)/sy))
            knots = sorted(set([mp.mpf(0),a,b,mp.inf]))
            f = lambda z: 2*density(z)*sx*sy*(z*z-min(z,a)*min(z,b))
            wanted = mp.quad(f, knots)
            self.assertLess(abs(wanted-sharp_loss(sx,sy,tx,ty)),mp.mpf("1e-45"))
        self.assertEqual(sharp_loss(0,2,3,4),0)
        self.assertEqual(sharp_loss(2,3,mp.inf,mp.inf),0)

    def test_guaranteed_threshold(self):
        for budget in (".1",".01",".001"):
            lo, hi = threshold(budget)
            self.assertGreaterEqual(sharp_loss(1,1,lo,lo),mp.mpf(budget))
            self.assertLessEqual(sharp_loss(1,1,hi,hi),mp.mpf(budget))

    def test_two_zero_covariance_witnesses(self):
        for rho in (-0.5,0,0.7):
            for t in (0.5,1,3):
                b, c = equal_magnitude_witness(rho,t)
                knots = sorted(set([mp.mpf(0),b,mp.mpf(t),mp.inf]))
                raw = mp.quad(lambda z: (1 if z < b else -1)*2*density(z)*z*z,knots)
                clipped = mp.quad(lambda z: (1 if z < b else -1)*2*density(z)*min(z,t)**2,knots)
                self.assertLess(abs(raw-rho),mp.mpf("1e-38"))
                self.assertLess(abs(clipped-c),mp.mpf("1e-38"))

    def test_all_empirical_pairings(self):
        x,y = ([Fraction(i) for i in col] for col in [[0,3,3,8,11],[-4,1,2,7,9]])
        bounds = empirical(x,y,2,4)
        possible = [empirical(x,list(p),2,4)["actual_loss"] for p in itertools.permutations(y)]
        self.assertEqual(bounds["minimum_loss"],min(possible))
        self.assertEqual(bounds["maximum_loss"],max(possible))

    def test_nist_dataset(self):
        y,x = norris()
        self.assertEqual(len(x),36)
        result=empirical(x,y,400,400)
        self.assertLessEqual(result["minimum_loss"],result["actual_loss"])
        self.assertLessEqual(result["actual_loss"],result["maximum_loss"])
        self.assertAlmostEqual(float(result["raw"]),117971.224506,places=6)


if __name__ == "__main__":
    unittest.main()

import itertools
import math
import unittest
import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr

from intervals import Bound, ONE, PI, SCALE, density_cdf
from joint_normal import joint_covariance
from plateau import plateau
from transport import CouplingBounds,exact_dual,rational


class CertificateTests(unittest.TestCase):
    def test_reference_integrals(self):
        mp.mp.dps=75
        self.assertLess(PI.lo/SCALE+0*mp.pi,mp.pi+mp.mpf("1e-15"))
        self.assertLess(mp.mpf(PI.lo)/SCALE,mp.pi)
        self.assertGreater(mp.mpf(PI.hi)/SCALE,mp.pi)
        for n in (0,1,4,9,17,31):
            x=mp.mpf(n)/4
            d,f=density_cdf(Bound.fraction(n,4))
            for v,value in [(d,mp.sqrt(2/mp.pi)*mp.exp(-x*x/2)),(f,mp.erf(x/mp.sqrt(2)))]:
                self.assertLessEqual(mp.mpf(v.lo)/SCALE,value)
                self.assertGreaterEqual(mp.mpf(v.hi)/SCALE,value)

    def test_duals_even_with_bad_assignment(self):
        rng=np.random.default_rng(726)
        for n in range(2,8):
            cost=rng.integers(0,1500,(n,n))
            truth=max(sum(int(cost[i,j]) for i,j in enumerate(p)) for p in itertools.permutations(range(n)))
            self.assertGreaterEqual(exact_dual(cost,rng.permutation(n)),truth)

    def test_hermite_against_conditional_normal(self):
        pdf=lambda z: math.exp(-z*z/2)/math.sqrt(2*math.pi)
        for r,a,b in [(0.5,1,1),(-0.4,0.3,1.2),(0.8,2,0.7),(0.2,0,1)]:
            sd=math.sqrt(1-r*r)
            def integrand(z):
                mu=r*z
                lo,hi=(-b-mu)/sd,(b-mu)/sd
                m=mu*(ndtr(hi)-ndtr(lo))+sd*(pdf(lo)-pdf(hi))+b*(1-ndtr(hi)-ndtr(lo))
                return max(-a,min(z,a))*m*pdf(z)
            reference=sum(quad(integrand,l,u,epsabs=1e-14)[0] for l,u in [(-12,-a),(-a,a),(a,12)])
            v=joint_covariance(rational(str(r)),rational(str(a)),rational(str(b)),41)
            self.assertLessEqual(v.lo/SCALE-3e-14,reference)
            self.assertGreaterEqual(v.hi/SCALE+3e-14,reference)

    def test_known_attaining_laws(self):
        base=CouplingBounds(20,ONE,ONE)
        end=base.maximum(ONE)[0]
        self.assertTrue(end.lo<=mp.mpf("0.5160585509617133")*SCALE+10**28)
        self.assertTrue(end.hi>=mp.mpf("0.5160585509617133")*SCALE-10**28)
        rho=rational("9/10")
        _,threshold,second=plateau(ONE,4)
        self.assertLess(threshold.hi,rho.lo)
        result,_=base.maximum(rho)
        self.assertLessEqual(result.lo,second.hi)
        self.assertGreaterEqual(result.hi,second.lo)
        lo,_=base.maximum(-rho)
        analytic=rho-(ONE-second)
        self.assertLessEqual((-lo).lo,analytic.hi)
        self.assertGreaterEqual((-lo).hi,analytic.lo)


if __name__=="__main__":
    unittest.main()

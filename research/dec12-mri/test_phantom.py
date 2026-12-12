"""Direct DFT, FFT, noise-boundary and exhaustive line-selection tests."""
import unittest
from itertools import combinations

import numpy as np
from numpy.testing import assert_allclose

from phantom import ambiguity, analytic_gap, folded, pair, result, transform
from design import DOMAIN, S, optimize, reduced, score


def swap(d):
    """Two point inserts, one in each of two alias pairs distance d apart."""
    a = np.zeros((64,64))
    b = np.zeros_like(a)
    a[0,32] = a[32+d,32] = 1
    b[32,32] = b[d,32] = 1
    return a,b


class TestSampling(unittest.TestCase):
    def test_aliased_pair(self):
        for n in (16,32,64,96,128):
            a,b = pair(n)
            self.assertEqual(np.count_nonzero(a-b),26)
            fa,fb = transform(a),transform(b)
            self.assertLess(float(np.max(np.abs(fa[::2]-fb[::2]))),1e-12)
            for v in (a,b):
                assert_allclose(folded(v),(v+np.roll(v,n//2,axis=0))/2,rtol=0,atol=1e-12)
            diff = np.linalg.norm(fa-fb,axis=1)
            self.assertEqual(int(np.argmax(diff[:n//2])),1)
            assert_allclose(diff,[analytic_gap(n,k) for k in range(n)],atol=1e-12)
            assert_allclose(np.linalg.norm(a-b),np.linalg.norm(fa-fb),atol=1e-12)

    def test_direct_sum(self):
        # The two unnormalized transform matrices each need a factor 1/sqrt(n).
        for n in (16,32,64):
            idx=np.arange(n)
            w=np.exp(-2j*np.pi*np.outer(idx,idx)/n)
            for image in pair(n):
                assert_allclose(w@image@w.T/n,transform(image),atol=3e-12,rtol=0)

    def test_threshold(self):
        model=result()
        a,b=(transform(obj)[1] for obj in pair())
        diff=b-a
        r=model["threshold"]
        self.assertAlmostEqual(np.linalg.norm(diff),2*r)
        self.assertAlmostEqual(np.linalg.norm((a+b)/2-a),r)
        self.assertAlmostEqual(np.linalg.norm((a+b)/2-b),r)
        for t in (0,.49,.499999,.500001,.51,1):
            sample=a+t*diff
            self.assertEqual(np.argmin([np.linalg.norm(sample-v) for v in (a,b)]),int(t>.5))
        rng=np.random.default_rng(2918)
        for _ in range(300):
            noise=rng.standard_normal(64)+1j*rng.standard_normal(64)
            sample=a+(r*.999999/np.linalg.norm(noise))*noise
            self.assertLess(np.linalg.norm(sample-a),np.linalg.norm(sample-b))

    def test_unknown_object(self):
        for n in (16,32,64,96):
            for k in range(1,n,2):
                a,b=ambiguity(n,k)
                self.assertGreaterEqual(min(a.min(),b.min()),0)
                self.assertLessEqual(max(a.max(),b.max()),1)
                self.assertGreater(np.linalg.norm(a-b),.5)
                delta=transform(a)-transform(b)
                assert_allclose(delta[[*range(0,n,2),k,n-k]],0,atol=2e-12)
                self.assertGreater(np.linalg.norm(delta),.5)

    def test_bad_parameters(self):
        for n in (0,1,-4,12,34,True,64.0):
            with self.assertRaises(ValueError):
                pair(n)
        for k in (0,-1,2,64,65,1.0):
            with self.assertRaises(ValueError):
                ambiguity(64,k)

    def test_all_designs(self):
        # Independent full two-dimensional numerical Fourier transforms.
        numeric=[]
        for d in range(1,32):
            a,b=swap(d)
            delta=transform(a)-transform(b)
            assert_allclose(delta[::2],0,atol=1e-12)
            numeric.append(np.linalg.norm(delta,axis=1)**2)
        numeric=np.asarray(numeric)
        for k in DOMAIN:
            for d in range(1,32):
                lo,hi=score(k,d)
                self.assertAlmostEqual(numeric[d-1,k],lo/(8*S),places=12)
                self.assertAlmostEqual(numeric[d-1,k],hi/(8*S),places=12)
        for r in range(1,64,2):
            self.assertEqual({reduced(r*d) for d in range(1,32)},set(range(1,32)))
        for count in range(1,5):
            data=optimize(count)
            values={ks:float(np.sqrt(numeric[:,ks].sum(axis=1).min()))
                    for ks in combinations(DOMAIN,count)}
            best=max(values.values())
            self.assertEqual(len(values),data["count"])
            self.assertAlmostEqual(best,data["best_gap_scaled"][0]/S,places=12)
            winners={ks for ks,v in values.items() if best-v<1e-12}
            self.assertEqual(winners,{tuple(row) for row in data["optimal_sets"]})
            self.assertEqual(len(winners),16)


if __name__ == "__main__":
    unittest.main()


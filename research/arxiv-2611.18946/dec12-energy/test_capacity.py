"""Boundary cases and exhaustive small checks for the sizing formula."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import unittest
import json
import shutil
import subprocess

from capacity import design
from dispatch import Plant, intervals, minimum

HERE = Path(__file__).resolve().parent


class SizingTests(unittest.TestCase):
    def test_losses(self):
        s = Plant.load(HERE/"losses.json")
        self.assertEqual(design(s,6)["reason"], "discharge_limit")
        self.assertEqual(design(s,7)["deficit_kWh"], F(19,15))
        result = design(s,8)
        self.assertEqual(result["least_capacity_kWh"], F(10,3))
        self.assertEqual(result["start_at_least_capacity_kWh"], [F(19,30), F(20,9)])
        self.assertIsNone(result["start_at_current_capacity_kWh"])
        self.assertTrue(design(s,F(46,5))["works_as_configured"])

    def test_unseen_load(self):
        # Individually each path can be served with perfect foresight.
        # The first command must be the same on both, so no causal policy exists.
        s = Plant(F(12), F(10), F(10), F(1), (F(0),F(5)), (F(0),F(1)),
                  (F(0),F(10)), (F(1),F(1)), F(1), F(1))
        for d in (s.lo,s.hi):
            self.assertIsNotNone(intervals(replace(s,demand=d,lo=d,hi=d),7))
        self.assertEqual(design(s,7)["reason"], "incompatible_end_charge")

    def test_small(self):
        count = 0
        for lo1,hi1,lo2,hi2,cap in product(range(4),repeat=5):
            if lo1>hi1 or lo2>hi2:
                continue
            low = (F(lo1),F(lo2))
            high = (F(hi1),F(hi2))
            s = Plant(F(2),F(2),F(2),F(1),low,low,high,(F(1),F(1)),F(1),F(1))
            result = design(s,cap)
            observed = []
            for B in range(7):
                for x in range(B+1):
                    feasible = intervals(replace(s,B=F(B),x=F(x)),cap) is not None
                    predicted = (result["possible"] and B >= result["least_capacity_kWh"]
                                 and result["minimum_start_kWh"] <= x <= B-result["minimum_headroom_kWh"])
                    self.assertEqual(feasible,predicted)
                    if feasible:
                        observed.append(B)
                    count += 1
            self.assertEqual(result["possible"],bool(observed))
            if observed:
                self.assertEqual(result["least_capacity_kWh"],min(observed))
        self.assertEqual(count,11200)

    def test_random(self):
        rng = Random(7347)
        cases = []
        for _ in range(300):
            n = rng.randint(1,8)
            b = rng.randint(0,10)
            lo = tuple(F(rng.randrange(9),2) for _ in range(n))
            hi = tuple(l+F(rng.randrange(13),2) for l in lo)
            s = Plant(F(b),F(rng.randrange(8)),F(rng.randrange(8)),F(rng.randint(0,b)),lo,lo,hi,
                      tuple(F(rng.randint(1,8),4) for _ in range(n)),
                      F(rng.randint(6,10),10),F(rng.randint(6,10),10))
            cap = F(rng.randint(0,20),2)
            for target in [cap, minimum(s)[0]]:
                result = design(s,target)
                self.assertEqual(result.get("works_as_configured",False),
                                 intervals(s,target) is not None)
                if result["possible"]:
                    B = result["least_capacity_kWh"]
                    start,end = result["start_at_least_capacity_kWh"]
                    self.assertLessEqual(start,end)
                    for x in [start,(start+end)/2,end]:
                        self.assertIsNotNone(intervals(replace(s,B=B,x=x),target))
                    gap = F(1,100000)
                    if start>gap:
                        self.assertIsNone(intervals(replace(s,B=B,x=start-gap),target))
                    if B-end>gap:
                        self.assertIsNone(intervals(replace(s,B=B,x=end+gap),target))
                    if B>=gap:
                        self.assertIsNone(intervals(replace(s,B=B-gap,x=min(B-gap,start)),target))
            result = design(s,cap)
            inp = dict(B=s.B,C=s.C,D=s.D,x=s.x,ec=s.eta_c,ed=s.eta_d,
                       rows=[dict(h=h,lo=l,mid=l,hi=u) for h,l,u in zip(s.hours,s.lo,s.hi)])
            cases.append([inp,cap,result])
        if shutil.which("node"):
            subprocess.run(["node",str(HERE/"test_demo.js"),"--sizing"],
                           input=json.dumps(cases,default=float),text=True,check=True)


if __name__ == "__main__":
    unittest.main()

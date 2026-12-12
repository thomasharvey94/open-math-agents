"""Independent exact checks of both planners. No third-party dependencies."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import unittest
import json
import shutil
import subprocess

import battery
import dispatch


HERE = Path(__file__).resolve().parent


def exhaustive(s):
    """Enumerate every contiguous interval and each possible affine support.

    Independent of the iterative algorithm in dispatch.minimum. Suitable only
    for short test horizons because this grows exponentially in their length.
    """
    n = len(s.hours)
    best = max(F(), max(s.hi) - s.D)
    for i in range(n):
        ceiling = s.x if i == 0 else min(
            s.B, s.x + sum(min(s.D, s.lo[t]) * s.hours[t]/s.eta_d for t in range(i,n)))
        for end in range(i+1,n+1):
            for choices in product("rcd",repeat=end-i):
                a = (s.x if end == n else F()) - ceiling
                j = F()
                for t, choice in enumerate(choices,i):
                    if choice == "r":
                        a -= s.C*s.hours[t]*s.eta_c
                    else:
                        k = s.hours[t] * (s.eta_c if choice == "c" else 1/s.eta_d)
                        a += k*s.hi[t]
                        j += k
                if j:
                    best = max(best, a/j)
    return best


class DispatchTests(unittest.TestCase):
    def test_examples(self):
        nominal = battery.Site.load(HERE/"day.json")
        self.assertEqual(battery.minimum(nominal.fixed())[0], 8)
        self.assertEqual(battery.minimum(nominal)[0], 9)
        flat = battery.sizing(nominal)
        self.assertEqual([flat[k] for k in ("level","capacity_needed","charge_needed","discharge_needed")],
                         [6,4,4,4])
        self.assertEqual(battery.sizing(replace(nominal,B=F(4)))["allowed_initial"], [2,2])
        lossy = dispatch.Plant.load(HERE/"losses.json")
        self.assertEqual(dispatch.minimum(lossy.fixed())[0], F(41,5))
        self.assertEqual(dispatch.minimum(lossy)[0], F(46,5))
        cycle = dispatch.Plant.load(HERE/"recharge.json")
        self.assertEqual(dispatch.minimum(cycle.ideal())[0], F(16,3))
        self.assertEqual(dispatch.minimum(cycle)[0], F(1600,281))

    def test_regeneration(self):
        for api, model, cases in [
            (battery,battery.Site,[("day","DayCheck"),("peaks","PeakCheck")]),
            (dispatch,dispatch.Plant,[("losses","LossCheck"),("durations","DurationCheck"),
                                     ("recharge","RechargeCheck")])]:
            for filename, proof in cases:
                obj = model.load(HERE/(filename+".json"))
                self.assertEqual(api.lean(obj,*api.minimum(obj),proof),
                                 (HERE/(proof+".lean")).read_text(encoding="utf8"))

    def test_invalid_inputs(self):
        s = dispatch.Plant.load(HERE/"recharge.json")
        for update in (dict(eta_c=0),dict(eta_d=F(11,10)),dict(hours=(1,0)),
                       dict(x=-1),dict(B=-1),dict(lo=(1,2)),dict(demand=())):
            with self.assertRaises(ValueError):
                replace(s, **update)
        with self.assertRaises(ValueError):
            dispatch.simulate(s, F(8), [1,8])
        with self.assertRaises(ValueError):
            dispatch.simulate(s, F(5), s.demand)

    def test_exact_random(self):
        rng = Random(20261212)
        cases = []
        for trial in range(120):
            n = rng.randint(1,5)
            b = rng.randint(0,8)
            lo = tuple(F(rng.randint(0,10),2) for _ in range(n))
            hi = tuple(l+F(rng.randint(0,8),2) for l in lo)
            d = tuple((l+h)/2 for l,h in zip(lo,hi))
            s = dispatch.Plant(F(b),F(rng.randint(0,8)),F(rng.randint(0,8)),
                               F(rng.randint(0,b)),d,lo,hi,
                               tuple(F(rng.randint(1,8),4) for _ in range(n)),
                               F(rng.randint(6,10),10),F(rng.randint(6,10),10))
            peak = dispatch.minimum(s)[0]
            fixed = dispatch.advance_notice(s)
            self.assertEqual(fixed["least_cap_kW"],max(peak,max(u-l for u,l in zip(hi,lo))))
            self.assertEqual(fixed["stored_kWh"][-1],s.x)
            self.assertEqual(peak, exhaustive(s), (trial,s))
            self.assertIsNone(dispatch.intervals(s,peak-F(1,100000)),trial)
            self.assertLessEqual(dispatch.minimum(s.fixed())[0], peak)
            self.assertLessEqual(dispatch.minimum(s.ideal())[0], peak)
            one = replace(s.ideal(),hours=(F(1),)*n)
            self.assertEqual(dispatch.minimum(one)[0], battery.minimum(one)[0])
            for path in product(*zip(lo,hi)):
                result = dispatch.simulate(s,peak,path)
                for p,demand in zip(fixed["battery_kW"],path):
                    self.assertTrue(0<=demand-p<=fixed["least_cap_kW"])
                self.assertGreaterEqual(result["loss_kWh"],0)
                self.assertEqual(result["stored_kWh"][-1],s.x)
                self.assertLessEqual(max(result["grid_kW"]),peak)
            dispatch.simulate(s,peak,s.demand)
            inp = dict(B=s.B, C=s.C, D=s.D, x=s.x, ec=s.eta_c, ed=s.eta_d,
                       rows=[dict(h=h,lo=l,mid=m,hi=u)
                             for h,l,m,u in zip(s.hours,s.lo,s.demand,s.hi)])
            cases.append([inp,peak,dispatch.minimum(s.fixed())[0]])
        if shutil.which("node"):
            subprocess.run(["node",str(HERE/"test_demo.js"),"--stdin"],
                           input=json.dumps(cases,default=float), text=True, check=True)


if __name__ == "__main__":
    unittest.main()


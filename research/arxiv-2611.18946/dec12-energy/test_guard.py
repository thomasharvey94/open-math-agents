"""Exact checks for forecast misses, replay data and proof regeneration."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random
import unittest

from dispatch import Plant, minimum, lean
from guard import replay,prepare
import sanctuary


HERE=Path(__file__).resolve().parent


class GuardTests(unittest.TestCase):
    def test_exhaustive_extremes(self):
        count = 0
        rand=Random(4412)
        for n in range(1,6):
            for _ in range(10):
                b=F(rand.randint(0,8))
                h=tuple(F(rand.randint(0,9),2) for _ in range(n))
                s=Plant(b,F(rand.randint(0,5)),F(rand.randint(0,5)),F(rand.randint(0,b.numerator)),
                        h,h,h,tuple(F(rand.randint(1,4),2) for _ in range(n)),
                        F(rand.randint(6,10),10),F(rand.randint(6,10),10))
                s=prepare(s)
                cap=minimum(s)[0]
                for actual in product(*[(F(),u/2,u,u+7) for u in s.hi]):
                    for spare in [True,False]:
                        result=replay(s,cap,actual,spare=spare)
                        self.assertEqual(result["stored_kWh"][-1],s.x)
                        self.assertLessEqual(result["peak_kW"],result["peak_ceiling_kW"])
                        self.assertGreaterEqual(result["loss_kWh"],0)
                        count+=1
        self.assertEqual(count,27280)

    def test_bad_path(self):
        s=Plant.load(HERE/"recharge.json")
        with self.assertRaises(ValueError):
            replay(s,10,[0,2])
        s=prepare(s)
        for d in ([1],[-2,4]):
            with self.assertRaises(ValueError):
                replay(s,10,d)

    def test_case(self):
        days=sanctuary.read_csv(HERE/"sanctuary-weekdays.csv")
        s=sanctuary.prepare(days)
        self.assertEqual(s,Plant.load(HERE/"sanctuary.json"))
        full=replace(s,x=s.B)
        for name,example,expected in [("SanctuaryCheck",s,F(74351,375)),("FullCheck",full,F(17887,95))]:
            self.assertEqual(minimum(example)[0],expected)
            self.assertEqual(lean(example,*minimum(example),name),(HERE/(name+".lean")).read_text(encoding="utf8"))
        for name,expected in sanctuary.file_contents(days).items():
            self.assertEqual(expected,(HERE/name).read_text(encoding="utf8"))
        bundle=json.loads((HERE/"battery.html").read_text(encoding="utf8").split("const office=",1)[1].split(";",1)[0])
        self.assertEqual(bundle["forecast"],json.loads((HERE/"sanctuary.json").read_text()))
        self.assertEqual(bundle["held"],{d.isoformat():list(map(float,days[d])) for d in sanctuary.DAYS[-5:]})
        study=sanctuary.study(days)
        trial=study["trials"][0]
        self.assertEqual(sum(t["miss_count"] for t in trial["days"]),34)
        self.assertEqual(study["design_for_190_kW"]["least_capacity_kWh"],F(1637,9))
        self.assertEqual(sum(t["overload_kW"]>0 for t in trial["days"]),3)


if __name__=="__main__":
    unittest.main()

import unittest
from fractions import Fraction as F
from itertools import product
from random import Random

from benchmark import STATIONS, fixed_point
from coordinates import coordinate_error
from stereo import Footprint, chart, dot, hull2, zero_area_pole


class StereoTests(unittest.TestCase):
    def test_coplanar_and_small(self):
        equator = [(1,0,0),(0,1,0),(-1,0,0),(0,-1,0)]
        for pts in [[],equator[:1],equator[:2],equator,equator+equator]:
            s = zero_area_pole(pts)
            self.assertNotIn(s,pts)
            self.assertEqual(dot(s,s),1)
            if len(pts)>2:
                self.assertEqual(s[2],0)
        self.assertIsNone(zero_area_pole(equator+[(0,0,1)]))

    def test_actual_projected_hull(self):
        equator = [(1,0,0),(0,1,0),(-1,0,0),(0,-1,0)]
        clouds = [equator+[(0,0,1)],equator+[(0,0,1),(0,0,-1)],
                  [fixed_point(lat,lon) for _,lat,lon in STATIONS]]
        rand = Random(359)
        for pts in clouds:
            model = Footprint(pts)
            for _ in range(80):
                s = chart(F(rand.randrange(-100,101),101),F(rand.randrange(-100,101),101),
                          rand.choice((-1,1)))
                if s not in pts:
                    self.assertEqual(model.area(s),model.projected_area(s))
            with self.assertRaises(ValueError):
                model.area(model.points[0])

    def test_certificate(self):
        pts = [fixed_point(lat,lon) for _,lat,lon in STATIONS]
        self.assertLess(coordinate_error(STATIONS,pts),F(2,10**11))
        model = Footprint(pts)
        result = model.certify((F(1),F(0),F(0)),F(1,50))
        self.assertLessEqual(result.upper-result.lower,F(1,50))
        for x,y,sign in product(range(-3,4),range(-3,4),(-1,1)):
            self.assertGreaterEqual(model.projected_area(chart(F(x,3),F(y,3),sign)),result.lower)


if __name__=='__main__':
    unittest.main()

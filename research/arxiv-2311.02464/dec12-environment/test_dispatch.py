"""Cross-check the launch criterion against the independent fixed-position solver."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import unittest

from dispatch import Walk, describe
from fallback import menu
from field_checks import read
from planning import locate

here=Path(__file__).resolve().parent


def possible(w,finish,delay):
    # A window [a,b] has maximum distance |x-(a+b)/2|+(b-a)/2.
    # A fixed midpoint with this additional cap allowance is equivalent.
    p=w.after(finish,delay)
    checks=[((o.left+o.right)/2,o.cap+p.route.rate*(o.right-o.left)/2) for o in p.offers]
    return any(locate(p.route,p.height,p.faults,live) is not None
               for live in combinations(checks,len(checks)-p.lost))


class DispatchTest(unittest.TestCase):
    def test_crossing(self):
        # Here the critical position is strictly inside the original band.
        data={"survey":{"length":4,"rate":1,"windows":[[0,4]],"steps":[],"caps":[4]},
              "threshold":3,"faults":0,"lost":0,"drift":1,"origin_km":0,"speed_kmh":4,
              "checks":[dict(name=str(x),km=x,left=x,right=x,cap=0,cost=1,minutes=0)
                        for x in [0,4]]}
        walk=Walk(data)
        plan=walk.search()
        self.assertEqual(plan.boundary,Q(1,2))
        self.assertEqual(plan.tight,Q(5,2))
        self.assertFalse(possible(walk,plan.finish,Q(1,2)-Q(1,10**35)))
        self.assertTrue(possible(walk,plan.finish,Q(1,2)))

    def test_walk(self):
        w=Walk(read(here/"walk.json"))
        best=w.search()
        self.assertEqual(describe(w,best),read(here/"walk-plan.json"))
        self.assertEqual(best.boundary,Q(9,60))
        self.assertEqual(w.margin(w.optimistic()),(Q(9,60),Q(47,10)))
        self.assertEqual(max(best.finish),w.completion_bound())
        self.assertTrue(possible(w,w.optimistic(),Q(9,60)))
        self.assertFalse(possible(w,best.finish,Q(9,60)-Q(1,10**35)))
        self.assertTrue(possible(w,w.times(w.jobs),0))

    def test_frontier(self):
        # Verify the price intervals with the midpoint oracle by checking
        # the route just before each endpoint and at the endpoint itself.
        data=menu()
        checks={o["name"]:o for o in data["checks"]}
        source=Q(0)
        for row in read(here/"fallback-plans.json"):
            self.assertEqual(Q(row["from_minute"]),source)
            if not row.get("no_plan"):
                w=Walk(dict(data,checks=[checks[name] for name in row["order"]]))
                self.assertEqual(sum(o.cost for o in w.problem.offers),Q(row["cost"]))
                s=w.evaluate(w.jobs)
                self.assertEqual(s.boundary*60,Q(row["until_exclusive"]))
                self.assertTrue(possible(w,s.finish,s.boundary))
                self.assertFalse(possible(w,s.finish,s.boundary-Q(1,10**30)))
                source=s.boundary*60
        self.assertEqual(source,Q(1869,4))

    def test_random_orders(self):
        rng=Random(200615)
        totals=[0,0]
        for _ in range(100):
            data=read(here/"walk.json")
            data.update(origin_km=rng.randrange(13),speed_kmh=Q(rng.randint(3,15),2),
                        lost=rng.randrange(2),drift=Q(rng.randint(2,12),100))
            for o in data["checks"]:
                o["minutes"]=rng.randrange(12)
            w=Walk(data)
            order=list(w.jobs)
            rng.shuffle(order)
            s=w.evaluate(order)
            self.assertTrue(possible(w,s.finish,max(0,s.boundary)))
            self.assertEqual(s.boundary<=0,possible(w,s.finish,0))
            if s.boundary>0:
                self.assertFalse(possible(w,s.finish,max(0,s.boundary-Q(1,10**20))))
            totals[int(s.boundary>0)]+=1
        self.assertTrue(all(totals))
        print("100 randomized routes, fail / work at launch:",totals)


if __name__=="__main__":
    unittest.main(verbosity=2)

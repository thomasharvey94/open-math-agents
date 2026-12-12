"""Exact tests of optimality, uncertainty, redundant checks and counterexamples."""
from dataclasses import replace
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
import unittest

from field_checks import Plan, Impossible, Problem, Offer, design, describe, load, read, verify
from test_transect import oracle
from drift_threshold import critical
from transect import Route, Witness


def brute_force(prob):
    # For a fixed hidden peak, the most permissive position in any window is
    # an endpoint. Test both, every second-round loss set and all purchases.
    def still_possible(live):
        options = [set(((o.left,o.cap),(o.right,o.cap))) for o in live]
        return any(oracle(prob.route,prob.height,prob.faults,locations)
                   for locations in product(*options))
    cached = {}
    best = None
    for size in range(len(prob.offers)+1):
        for chosen in combinations(prob.offers,size):
            fee = sum(o.cost for o in chosen)
            if best is not None and fee>=best:
                continue
            for live in combinations(chosen,max(0,size-prob.lost)):
                if live not in cached:
                    cached[live]=still_possible(live)
                if cached[live]:
                    break
            else:
                best=fee
    return best


class Robust(unittest.TestCase):
    def test_priced_plan(self):
        here=Path(__file__).resolve().parent
        p=load(read(here/'river.json'))
        cert=read(here/'river-plan.json')
        verify(p,cert)
        sol=design(p)
        self.assertEqual(sol.cost,31)
        self.assertEqual(len(sol.chosen),6)
        self.assertEqual(describe(p,sol),cert)
        self.assertEqual(design(replace(p,lost=0)).cost,14)
        for damaged in [replace(sol,chosen=sol.chosen[:-1],cost=27),
                        replace(sol,cost=30),replace(sol,weights=(Q(0),)*len(sol.weights))]:
            with self.assertRaises(ValueError):
                damaged.verify(p)
        self.assertEqual(design(replace(p,lost=2)).cost,50)
        witness=design(replace(p,lost=3))
        self.assertIsInstance(witness,Impossible)
        with self.assertRaises(ValueError):
            witness.verify(p)

    def test_time(self):
        here=Path(__file__).resolve().parent
        r=read(here/'timed-river.json')
        t=critical(r)
        self.assertEqual(t,Q(1,12))
        q=load(r)
        self.assertEqual(q.route.maximum(1).peak,Q(121,20))
        self.assertEqual(design(q).cost,11)
        for rate in [Q(0),t-Q(1,10**40),t,t+Q(1,10**40),1]:
            p=load(dict(r,drift=rate))
            self.assertEqual(isinstance(p.route.decide(6,1),Witness),rate>=t)
        empty=dict(r,survey=dict(r["survey"],hours=[0]*7))
        self.assertIsNone(critical(empty))
        self.assertEqual(critical(dict(empty,threshold=Q(23,4))),0)
        for data in [dict(r,drift=-1),dict(r,survey=dict(r["survey"],hours=[1]))]:
            with self.assertRaises(ValueError):
                load(data)

    def test_no_slack(self):
        # All original caps may fail. A single station at 2 with radius 2
        # cannot exclude the endpoints 0 and 4, but any positive slack does.
        q=Route(4,1,[0],[(0,4)],[])
        o=Offer("test",Q(2),Q(2),Q(1),Q(3))
        p=Problem(q,Q(3),1,0,(o,))
        self.assertIsInstance(design(p),Impossible)
        better=replace(o,cap=1-Q(1,10**34))
        self.assertEqual(design(replace(p,offers=(better,))).cost,3)
        less=replace(better,right=2+Q(1,10**34))
        self.assertIsInstance(design(replace(p,offers=(less,))),Impossible)
        self.assertEqual(design(Problem(q,Q(9),0,10,())).cost,0)
        with self.assertRaises(ValueError):
            replace(p,offers=(o,o))

    def test_exhaustive_reference(self):
        rng=Random(72077)
        totals=[0,0,0]
        for _ in range(90):
            length=6
            pts=sorted(rng.randrange(length+1) for _ in range(rng.randint(1,3)))
            q=Route(length,Q(rng.randrange(1,4),2),[Q(rng.randrange(3,15),2) for _ in pts],
                    [(rng.randint(0,p),rng.randint(p,length)) for p in pts],
                    [(0,b-a+1) for a,b in zip(pts,pts[1:])])
            offers=[]
            for j in range(rng.randint(1,5)):
                x=Q(rng.randint(0,11),2)
                offers.append(Offer(str(j),x,x+Q(rng.randint(0,1),2),
                                    Q(rng.randint(0,6),2),Q(rng.randint(0,40),3)))
            p=Problem(q,Q(rng.randint(4,15),2),rng.randint(0,len(pts)),
                      rng.randint(0,2),tuple(offers))
            expected=brute_force(p)
            result=design(p)
            verify(p,describe(p,result))
            actual=result.cost if isinstance(result,Plan) else None
            self.assertEqual(actual,expected)
            totals[0 if actual is None else 1 if actual==0 else 2]+=1
        self.assertTrue(all(totals))
        print("Independent reference, impossible / free / paid:",totals)


if __name__=="__main__":
    unittest.main(verbosity=2)

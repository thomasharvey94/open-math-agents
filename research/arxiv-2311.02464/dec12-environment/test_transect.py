"""Independent exact tests. Run python test_transect.py in this directory."""

from itertools import combinations, product
from fractions import Fraction as Q
from random import Random
import unittest

from transect import Route, Witness, Obstruction, _matching_cover
from planning import bands, grid_plan, locate, maximum_after, recommended


def feasible_graph(count, edges):
    """Bellman–Ford feasibility test. A negative cycle contradicts the inequalities."""
    s = [Q(0)] * count
    for _ in range(count):
        changed = False
        for i, j, c in edges:
            if s[i] + c < s[j]:
                s[j] = s[i] + c
                changed = True
        if not changed:
            return True
    return False


def oracle(route, h, faults, trusted=(), point=None):
    """Try every fault set and every sign of each remaining absolute value.

    This uses only raw input constraints, a variable for the unknown peak
    location, and a generic negative-cycle test. No prefix cut, closed
    distance table, interval packing or matching code is used.
    """
    x = len(route.cap)
    fixed = [(0, x, route.length), (x, 0, 0)]
    if point is not None:
        fixed.extend([(0, x, point), (x, 0, -point)])
    for i, (a, b) in enumerate(route.windows, 1):
        fixed.extend([(0, i, b), (i, 0, -a)])
    for i, (a, b) in enumerate(route.steps, 1):
        fixed.extend([(i, i+1, b), (i+1, i, -a)])
    for bad in combinations(route.indices, min(faults, len(route.indices))):
        active = [i for i in route.indices if i not in bad and route.cap[i] < h]
        for signs in product([0, 1], repeat=len(active)+len(trusted)):
            edges = fixed.copy()
            for i, sign in zip(active, signs):
                delta = (route.cap[i] - h)/route.rate
                edges.append((i, x, delta) if sign else (x, i, delta))
            for (z,u), sign in zip(trusted, signs[len(active):]):
                r = (h-u)/route.rate
                edges.append((0, x, z-r) if sign else (x, 0, -z-r))
            if feasible_graph(x+1, edges):
                return True
    return False


def sample(step=('1.5', '2.5')):
    return Route(12, 1, [3, 3, 3, '3.5', 3, 3, 3],
                 [(0, 0), (1, 3), (3, 5), (5, 7), (7, 9), (9, 11), (12, 12)],
                 [step]*6)


class TestSurvey(unittest.TestCase):
    def test_exact_example(self):
        q = sample()
        self.assertEqual(q.maximum(0).peak, Q(9, 2))
        self.assertEqual(q.maximum(1).peak, Q(23, 4))
        self.assertEqual(sample((0, 12)).maximum(1).peak, Q(25, 4))
        # Equal to the maximum is possible. Any value above it is ruled out.
        self.assertIsInstance(q.decide(Q(23, 4), 1), Witness)
        self.assertIsInstance(q.decide(Q(23, 4)+Q(1, 10**40), 1), Obstruction)
        self.assertEqual(q.upper_bound(Q(23, 4), 1).rows,
                         (((1,1),(2,2)), ((2,2),(1,3)), ((1,3),(2,4)), ((2,4),(3,5)),
                          ((3,5),(4,6)), ((4,6),(5,7)), ((6,6),(5,7)), ((6,6),(7,7))))
        with self.assertRaises(ValueError):
            q.upper_bound(Q(23, 4)-Q(1, 10**40), 1)
        with self.assertRaises(ValueError):
            Obstruction((((1,1), (1,1)),)*8).verify(q, 6, 1)

    def test_degenerate_and_invalid(self):
        q = Route(0, '0.2', [4, 2, 5], [(0, 0)]*3, [(0, 0)]*2)
        for f, value in enumerate([2, 4, 5]):
            self.assertEqual(q.maximum(f).peak, value)
        self.assertIsInstance(q.decide(10**9, 3), Witness)
        with self.assertRaises(ValueError):
            q.maximum(3)
        for params in [(1, 1, [1, 2], [(0, 0), (1, 1)], [(0, 0)]),
                       (1, 0, [1], [(0, 1)], []), (1, 1, [-1], [(0, 1)], [])]:
            with self.assertRaises(ValueError):
                Route(*params)
        with self.assertRaises(TypeError):
            Route(1, 0.2, [1], [(0, 1)], [])

    def test_followup_example(self):
        q = sample((0,12))
        self.assertEqual(bands(q, 6, 1), [(0,0), (4,Q(9,2)), (6,6), (Q(15,2),8), (12,12)])
        plan = recommended(q, 6, 1, 3, range(0,13,3))
        self.assertEqual(plan, [6,0,12])
        for k, bound in enumerate([Q(25,4), 6, 6, Q(11,2)]):
            follow = [(x,3) for x in plan[:k]]
            self.assertEqual(maximum_after(q, 1, follow).peak, bound)
            self.assertTrue(oracle(q, bound, 1, follow))
            self.assertFalse(oracle(q, bound + Q(1,10**12), 1, follow))
        self.assertIsNone(grid_plan(q, 6, 1, 3, [3,6,9]))
        self.assertEqual(grid_plan(sample(), 6, 1, 3, []), [])

    def test_followup_oracle(self):
        rng = Random(95276)
        for _ in range(45):
            n = rng.randint(2, 5)
            pts = sorted(rng.randint(0, 10) for _ in range(n))
            q = Route(10, Q(rng.randint(1, 9), 5), [rng.randint(0, 8) for _ in pts],
                      [(max(0,p-1),min(10,p+1)) for p in pts],
                      [(max(0,b-a-1), b-a+1) for a,b in zip(pts,pts[1:])])
            f = rng.randrange(n)
            trusted = [(Q(rng.randint(0,20),2), rng.randint(0, 6)) for _ in range(2)]
            w = maximum_after(q, f, trusted)
            for h in [w.peak, w.peak+Q(1,10**8)]:
                self.assertEqual(locate(q,h,f,trusted) is not None, oracle(q,h,f,trusted))
            h = Q(rng.randint(0,24),2)
            intervals = bands(q,h,f)
            for x in [Q(i,2) for i in range(21)]:
                self.assertEqual(any(a<=x<=b for a,b in intervals), oracle(q,h,f,point=x))
            sites = [0, 4, 6, 10]
            cap = rng.randint(0,6)
            plan = grid_plan(q, h, f, cap, sites)
            brute = next((m for m in range(5) for s in combinations(sites,m)
                          if locate(q,h,f,[(x,cap) for x in s]) is None), None)
            self.assertEqual(None if plan is None else len(plan), brute)

    def test_matching_all_three_by_four(self):
        # Equal-sized disjoint edge packing and vertex cover certify optimality.
        for mask in range(1 << 12):
            adj = {i: [j+3 for j in range(4) if (mask >> (4*i+j)) & 1] for i in range(3)}
            packing, cover = _matching_cover(adj)
            self.assertEqual(len(packing), len(cover))
            self.assertEqual(len(set(sum(packing, ()))), 2*len(packing))
            self.assertTrue(all(u in cover or v in cover for u in adj for v in adj[u]))

    def test_against_independent_feasibility_oracle(self):
        rng = Random(872022)
        for _ in range(120):
            n, length = rng.randint(1, 6), rng.randint(0, 18)
            pts = sorted(rng.randint(0, length) for _ in range(n))
            win = [(rng.randint(0, p), rng.randint(p, length)) for p in pts]
            steps = [(rng.randint(0, b-a), rng.randint(b-a, length)) for a,b in zip(pts, pts[1:])]
            q = Route(length, Q(rng.randint(1, 12), 5),
                      [Q(rng.randint(0, 23), 3) for _ in pts], win, steps)
            faults = rng.randrange(n)
            peak = q.maximum(faults).peak
            for h in [peak, peak + Q(1, 1000000), Q(rng.randint(0, 120), 5)]:
                claim = q.decide(h, faults)
                self.assertTrue(claim.verify(q, h, faults))
                self.assertEqual(isinstance(claim, Witness), oracle(q, h, faults))


if __name__ == '__main__':
    unittest.main(verbosity=2)

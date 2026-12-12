"""Exact certificates for a possible unseen peak in an ordered one-dimensional survey.

Use rational inputs. A unit is a reading, so a failure budget here counts
individual caps that may be violated. Movement constraints always hold.
Index zero is a fixed origin independent of the actual measurements.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from operator import le, lt


def rational(value):
    if not isinstance(value, (int, Q, str)) or isinstance(value, bool):
        raise TypeError("Pass exact numbers as integers, Fractions or decimal strings")
    return Q(value)


def check(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Witness:
    peak: Q
    location: Q
    coordinates: tuple[Q, ...]
    bad: frozenset[int]

    def field(self, route, x):
        return max(Q(0), self.peak - route.rate * abs(rational(x) - self.location))

    def verify(self, route, height, faults):
        """Independently check the constructed profile and original location limits."""
        check(self.peak >= height and 0 <= self.location <= route.length, "Invalid peak")
        check(len(self.bad) <= faults and self.bad.issubset(route.indices), "Invalid bad set")
        p = self.coordinates
        check(len(p) == len(route.cap) and p[0] == 0, "Invalid coordinate count or origin")
        for i in route.indices:
            low, high = route.windows[i - 1]
            check(low <= p[i] <= high, "Location outside its interval")
            if i > 1:
                low, high = route.steps[i - 2]
                check(low <= p[i] - p[i - 1] <= high, "Movement outside its interval")
            if i not in self.bad:
                check(self.field(route, p[i]) <= route.cap[i], "Valid cap violated")
        return True


@dataclass(frozen=True)
class Obstruction:
    # bad_count+1 disjoint edges for each prefix, including all-left and all-right
    rows: tuple[tuple[tuple[int, int], ...], ...]
    # False proves peak < height. True proves peak <= height, as in PeakBound.lean.
    inclusive_bound: bool = False

    def verify(self, route, height, faults):
        obstructs = le if self.inclusive_bound else lt
        check(len(self.rows) == len(route.cap), "Missing cut")
        for cut, row in enumerate(self.rows):
            check(len(row) > faults, "Too few independent conflicts")
            used = set()
            for i, j in row:
                check(i not in used and j not in used, "Conflicts overlap")
                check(i in route.indices and j in route.indices, "Unknown reading")
                used.update((i, j))
                if i == j:
                    reach = route.length + route.d[i][0] if i <= cut else route.d[0][i]
                    check(obstructs(route.cap[i] + route.rate * reach, height), "Invalid singleton")
                else:
                    check(i <= cut < j, "Pair fails to straddle the cut")
                    check(obstructs(route.cap[i] + route.cap[j] + route.rate * route.d[i][j], 2 * height),
                          "Invalid pair")
        return True


def _matching_cover(adj):
    """Return a matching and a vertex cover of equal size, checking both."""
    match_l, match_r = {}, {}
    while True:
        queue = deque(u for u in adj if u not in match_l)
        reached = set(queue)
        parent = {}
        tip = None
        while queue and tip is None:
            u = queue.popleft()
            for v in adj[u]:
                if v in parent or match_l.get(u) == v:
                    continue
                parent[v] = u
                if v not in match_r:
                    tip = v
                    break
                w = match_r[v]
                if w not in reached:
                    reached.add(w)
                    queue.append(w)
        if tip is None:
            cover = (set(adj) - reached) | set(parent)
            check(len(cover) == len(match_l) == len(match_r), "Cardinality mismatch")
            check(all(u in cover or v in cover for u in adj for v in adj[u]), "Uncovered edge")
            check(all(v in adj[u] and match_r[v] == u for u, v in match_l.items()),
                  "Invalid matching")
            return tuple(sorted(match_l.items())), cover
        while tip is not None:
            u = parent[tip]
            old = match_l.get(u)
            match_l[u], match_r[tip] = tip, u
            tip = old


class Route:
    def __init__(self, length, rate, caps, windows, steps):
        self.length, self.rate = rational(length), rational(rate)
        self.cap = (Q(0),) + tuple(map(rational, caps))
        self.indices = range(1, len(self.cap))
        self.windows = tuple((rational(a), rational(b)) for a, b in windows)
        self.steps = tuple((rational(a), rational(b)) for a, b in steps)
        check(self.length >= 0 and self.rate > 0, "Invalid length or gradient bound")
        check(all(u >= 0 for u in self.cap), "Caps must be nonnegative")
        n = len(self.indices)
        check(n and len(self.windows) == n and len(self.steps) == n-1, "Dimension mismatch")
        check(all(0 <= a <= b <= self.length for a, b in self.windows), "Invalid window")
        check(all(0 <= a <= b for a, b in self.steps), "Invalid step")
        # d[i][j] is an upper bound on position[j] - position[i].
        d = [[self.length for _ in self.cap] for _ in self.cap]
        labels = range(n+1)
        for i in labels:
            d[i][i] = Q(0)
        for i, (a, b) in enumerate(self.windows, 1):
            d[0][i], d[i][0] = b, -a
        for i, (a, b) in enumerate(self.steps, 1):
            d[i][i+1], d[i+1][i] = min(self.length, b), -a
        for k in labels:
            for i in labels:
                for j in labels:
                    d[i][j] = min(d[i][j], d[i][k]+d[k][j])
        check(all(d[i][i] == 0 for i in labels), "Inconsistent position or movement limits")
        self.d = tuple(map(tuple, d))

    def _cover(self, cut, h, obstructs=lt, limits=None):
        start, end = (Q(0), self.length) if limits is None else limits
        forced = set()
        for i in self.indices:
            reach = end + self.d[i][0] if i <= cut else self.d[0][i] - start
            if obstructs(self.cap[i] + self.rate * reach, h):
                forced.add(i)
        adj = {i: [j for j in range(cut + 1, len(self.cap))
                   if j not in forced and
                   obstructs(self.cap[i] + self.cap[j] + self.rate*self.d[i][j], 2*h)]
               for i in range(1, cut + 1) if i not in forced}
        matching, cover = _matching_cover(adj)
        return tuple((i, i) for i in sorted(forced)) + matching, frozenset(cover | forced)

    def _spike(self, cut, h, bad, limits=None):
        labels = range(len(self.cap))
        b = [h - self.cap[j] if j > cut and j not in bad else -self.rate*self.length
             for j in labels]
        if limits is not None:
            b[0] = -self.rate*limits[1]
        s = [max(b[j] - self.rate*self.d[i][j] for j in labels) for i in labels]
        p = tuple((si - s[0])/self.rate for si in s)
        return Witness(h, -s[0]/self.rate, p, bad)

    def decide(self, height, faults):
        """Could a peak of at least this height be consistent with the survey?"""
        height = rational(height)
        check(height >= 0 and type(faults) is int and faults >= 0, "Invalid threshold or budget")
        rows = []
        for cut in range(len(self.cap)):
            packing, bad = self._cover(cut, height)
            if len(bad) <= faults:
                w = self._spike(cut, height, bad)
                w.verify(self, height, faults)
                return w
            rows.append(packing[:faults + 1])
        no = Obstruction(tuple(rows))
        no.verify(self, height, faults)
        return no

    def maximum(self, faults):
        """Compute the exact highest admissible excursion and return its witness."""
        check(type(faults) is int and 0 <= faults < len(self.indices),
              "A bounded maximum requires at least one valid reading")
        # A cut with fixed failures imposes only these closed upper bounds.
        hs = {Q(0)}
        for i in self.indices:
            hs.add(self.cap[i] + self.rate*(self.length + self.d[i][0]))
            hs.add(self.cap[i] + self.rate*self.d[0][i])
            for j in range(i+1, len(self.cap)):
                hs.add((self.cap[i] + self.cap[j] + self.rate*self.d[i][j])/2)
        hs = sorted(hs)
        lo, hi = 0, len(hs)
        while lo + 1 < hi:
            mid = (lo + hi)//2
            if isinstance(self.decide(hs[mid], faults), Witness):
                lo = mid
            else:
                hi = mid
        w = self.decide(hs[lo], faults)
        check(isinstance(w, Witness), "Nonnegative base level should be possible")
        self.upper_bound(w.peak, faults)
        return w

    def upper_bound(self, height, faults):
        """Prove that a peak strictly exceeding this height is impossible."""
        height = rational(height)
        check(height >= 0 and type(faults) is int and faults >= 0, "Invalid threshold or budget")
        rows = []
        for cut in range(len(self.cap)):
            packing, bad = self._cover(cut, height, le)
            check(len(bad) > faults, "This bound is too low")
            rows.append(packing[:faults + 1])
        certificate = Obstruction(tuple(rows), inclusive_bound=True)
        certificate.verify(self, height, faults)
        return certificate

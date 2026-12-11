"""Replay physical-state and derivative checks independently of the compressed calculation."""
from fractions import Fraction as F
from itertools import chain

from link_importance import evaluate, single_replacement_ratings
from planner import EDGES, layouts


def brute(rows):
    # Construct actual site labels. Empty paths identify vertices permanently.
    fixed = []
    links = []
    sites = 10
    for (u, v), row in zip(EDGES, rows):
        if not row:
            fixed.append((u, v))
            continue
        path = [u, *range(sites, sites + len(row) - 1), v]
        sites += len(row) - 1
        links.extend(zip(path, path[1:]))
    probabilities = list(chain.from_iterable(rows))
    available = F(0)
    sensitivity = [F(0)] * len(links)
    for kept in range(1 << len(links)):
        adj = [[] for _ in range(sites)]
        working = [bool(kept & (1 << i)) for i in range(len(links))]
        for u, v in fixed + [link for link, up in zip(links, working) if up]:
            adj[u].append(v)
            adj[v].append(u)
        reached, stack = {0}, [0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in reached:
                    reached.add(v)
                    stack.append(v)
        if len(reached) != sites:
            continue
        terms = [p if up else 1-p for p, up in zip(probabilities, working)]
        product = F(1)
        for t in terms:
            product *= t
        available += product
        for j, up in enumerate(working):
            partial = F(1) if up else F(-1)
            for k, term in enumerate(terms):
                if j != k:
                    partial *= term
            sensitivity[j] += partial
    return available, sensitivity


if __name__ == "__main__":
    # Includes loops following contraction, zero/one probabilities and internal sites.
    for rows in ([[F(1,3), F(1)], [], [F(3,4)], [], [F(2,3), F(0), F(5,7)]]
                 + [[] for _ in range(10)],
                 [[F(2,3), F(4,5)], [F(3,4)], [], [], [F(1,4)], [], [],
                  [F(0)], [F(1)], [], [], [F(1,2)], [], [], [F(4,5)]]):
        value, influence = evaluate(rows)
        assert (value, list(chain.from_iterable(influence))) == brute(rows)
    m, p = 38, F(19,20)
    for mask, counts in layouts(m):
        rows = [[p] * (m//15 + ((mask >> i) & 1)) for i in range(15)]
        value, importance = evaluate(rows)
        assert value == sum(c*p**(m-k)*(1-p)**k for k,c in enumerate(counts))
        # Sum of individual derivatives equals the ordinary iid derivative.
        derivative = sum(c*((m-k)*p**(m-k-1)*(1-p)**k
                             - (k*p**(m-k)*(1-p)**(k-1) if k else 0))
                         for k,c in enumerate(counts))
        assert derivative == sum(chain.from_iterable(importance))
        best = max((d,i,j) for i,row in enumerate(importance) for j,d in enumerate(row))
        worst = min((d,i,j) for i,row in enumerate(importance) for j,d in enumerate(row))
        change = F(1,25)
        for d,i,j in (best,worst):
            improved = [row.copy() for row in rows]
            improved[i][j] += change
            assert evaluate(improved)[0] == value + change*d
        print("mask", mask, "availability", float(value))
        print("best corridor(s)", [e for e,row in zip(EDGES,importance) if max(row)==best[0]],
              "upgrade gain", float(change*best[0]))
        print("least sensitive corridor(s)", [e for e,row in zip(EDGES,importance) if min(row)==worst[0]],
              "upgrade gain", float(change*worst[0]))
        target = F(915,1000)
        ratings = single_replacement_ratings(rows,target)
        assert sum(r is not None for row in ratings for r in row) == 24
        for i,row in enumerate(ratings):
            for k,r in enumerate(row):
                if r is None:
                    assert value + (1-p)*importance[i][k] < target
                else:
                    assert p <= r <= 1 and value + (r-p)*importance[i][k] == target

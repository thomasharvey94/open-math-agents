import importlib.util
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random
import sys

import numpy as np


spec = importlib.util.spec_from_file_location("transport",Path(__file__).with_name("transport.py"))
t = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = t
spec.loader.exec_module(t)


def enumerate_cost(c,s,d):
    @lru_cache(None)
    def best(j,remaining):
        if j==len(d):
            assert sum(remaining)==0
            return 0
        choices = (x for x in product(*(range(min(d[j],v)+1) for v in remaining)) if sum(x)==d[j])
        return min(sum(q*int(c[i,j]) for i,q in enumerate(x)) +
                   best(j+1,tuple(v-q for v,q in zip(remaining,x))) for x in choices)
    return best(0,tuple(s))


def test():
    rng = Random(352)
    for _ in range(60):
        m,n = rng.randrange(1,4),rng.randrange(1,7)
        c = np.array([[rng.randrange(-9,10) for _ in range(n)] for _ in range(m)])
        d = [rng.randrange(3) for _ in range(n)]
        s = [0]*m
        for _ in range(sum(d)):
            s[rng.randrange(m)] += 1
        labels = [rng.randrange(3) for _ in range(n)]
        opt = enumerate_cost(c,s,d)
        result = t.solve(c,s,d,labels)
        assert result.lower==result.upper==opt
        loose = t.solve(c,s,d,labels,tolerance=10000)
        assert loose.lower <= opt <= loose.upper
        for prices in ([0]*m,[F(rng.randrange(-3,4),3) for _ in range(m)]):
            assert loose.upper-opt <= t.aggregation_bound(c,s,d,labels,prices)
        assert all(a["groups"]<b["groups"] and b["upper"]<=a["upper"]
                   for a,b in zip(result.history,result.history[1:]))
        rhs = [F(0)]*n
        lhs = [F(0)]*m
        cost = 0
        for i,j,flow in result.shipments(d):
            rhs[j]+=flow
            lhs[i]+=flow
            cost+=int(c[i,j])*flow
        assert lhs==s and rhs==d and cost==opt

        # For any tariff table, manufacturing supplier totals at the maxima
        # makes the single-group loss bound sharp. Integer supplies suffice.
        if sum(d):
            mean = [F(sum(int(c[i,j])*d[j] for j in range(n)),sum(d)) for i in range(m)]
            sharp_s = [0]*m
            for j in range(n):
                i = max(range(m),key=lambda i:mean[i]-int(c[i,j]))
                sharp_s[i] += d[j]
            z = t.solve(c,sharp_s,d,[0]*n,tolerance=10000)
            assert z.upper-enumerate_cost(c,sharp_s,d) == t.aggregation_bound(c,sharp_s,d,[0]*n)

    # More than 2^52 units forces the exact network-simplex fallback.
    cap = 2**52+1
    result = t.solve([[0,7],[8,0]],[cap,cap],[cap,cap])
    assert result.upper==result.lower==0
    print("60 enumerated transport instances, sharp bounds, row prices and exact fallback passed.")


if __name__=="__main__":
    test()

"""Exact finite-state costs for iid, fully charged inspection batches."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb


def uniform_mixture(n, size_probabilities):
    law = {}
    for k, prob in size_probabilities.items():
        if not 1 <= k <= n:
            raise ValueError("batch sizes must lie between 1 and n")
        for ids in combinations(range(n), k):
            law[sum(1 << i for i in ids)] = F(prob)/comb(n,k)
    return law


def expected_cost(quota, law):
    if any(type(q) != int or q < 0 for q in quota):
        raise ValueError("nonnegative integer quotas required")
    if sum(law.values()) != 1 or any(v < 0 for v in law.values()):
        raise ValueError("probabilities must sum to one")
    if any(type(s) != int or not 0 <= s < 1 << len(quota) for s in law):
        raise ValueError("batch mask outside type set")
    mu = sum(w*s.bit_count() for s,w in law.items())
    @cache
    def value(x):
        if not any(x):
            return F(0)
        gain = F(0)
        downstream = F(0)
        for s,w in law.items():
            y = tuple(max(0,q-((s >> i)&1)) for i,q in enumerate(x))
            if y != x and w:
                gain += w
                downstream += w*value(y)
        if gain == 0:
            raise ValueError("a required type never arrives")
        return (mu+downstream)/gain
    return value(tuple(quota))


def rates(n, law):
    mu = sum(w*s.bit_count() for s,w in law.items())
    return {d:sum((w for s,w in law.items() if s & d == d), F(0))/mu
            for d in range(1,1<<n)}


if __name__ == "__main__":
    first = uniform_mixture(4, {1:F(1,2), 4:F(1,2)})
    bigger = uniform_mixture(4, {2:F(1,2), 4:F(1,2)})
    assert expected_cost((1,1,0,0),first) == F(14,3)
    assert expected_cost((1,1,0,0),bigger) == F(52,11)
    print("Random-size policies", expected_cost((1,1,0,0),first),
          expected_cost((1,1,0,0),bigger))
    def all_once_ie(law):
        mu = sum(w*s.bit_count() for s,w in law.items())
        return sum((-1)**(d.bit_count()+1)*mu/sum(w for s,w in law.items() if s & d)
                   for d in range(1,16))
    costs = expected_cost((1,)*4,first), expected_cost((1,)*4,bigger)
    assert costs == (all_once_ie(first),all_once_ie(bigger)) == (F(69,14), F(59,11))
    rounds = costs[0]/F(5,2), costs[1]/3
    overhead = (costs[1]-costs[0])/(rounds[0]-rounds[1])
    assert overhead == F(1005,424)
    print("All four stations", costs, "break-even setup cost", overhead)
    for q in [(1,1,1,1),(2,1,1,1),(2,2,1,1),(1,1,2,2)]:
        print(q, expected_cost(q,first), expected_cost(q,bigger))
    single = {1:F(9,10),2:F(1,10)}
    full = {3:F(1)}
    assert expected_cost((20,1),single) <= F(200,9)+10 < expected_cost((20,1),full)
    print("Unequal frequencies",float(expected_cost((20,1),single)),
          expected_cost((20,1),full))

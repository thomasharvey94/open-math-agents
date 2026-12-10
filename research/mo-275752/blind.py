"""Construct a covariance-free survey predictor for two exact, known response designs."""
from collections import Counter
from fractions import Fraction as F

import networkx as nx


def allocate(stride):
    n = 100
    # One unit = 1/19800. Each input draw has mass 20 units.
    counts = Counter(tuple(i for i in range(n) if (j-stride*i)%990 < 99+4*i)
                     for j in range(990))
    graph = nx.DiGraph()
    source, sink = "source", "sink"
    for i in range(n):
        graph.add_edge(source, i, capacity=99)
    for mask, count in counts.items():
        graph.add_edge(mask, sink, capacity=20*count)
        for i in mask:
            graph.add_edge(i, mask, capacity=9900)
    value, flow = nx.maximum_flow(graph, source, sink)
    assert value == 9900
    allocations = {mask: {i: flow[i][mask] for i in mask if flow[i][mask]}
                   for mask in counts}
    for i in range(n):
        assert sum(a.get(i,0) for a in allocations.values()) == 99
    for mask, a in allocations.items():
        assert set(a) <= set(mask) and sum(a.values()) <= 20*counts[mask]
    return counts, allocations


def expected_loss(counts, allocations, loadings):
    # Unit-diagonal covariance diag(1-l_i²) + llᵀ, all rational.
    def variance(weights):
        return (sum(a*b for a,b in zip(weights,loadings))**2 +
                sum(a*a*(1-b*b) for a,b in zip(weights,loadings)))
    n=len(loadings)
    weights=[1]*n
    total=variance(weights)
    single=[]
    for i in range(n):
        weights[i] -= n
        single.append(variance(weights))
        weights[i] += n
    randomized=deterministic=0
    for mask,count in counts.items():
        mass=count*20
        a=allocations[mask]
        randomized += (mass-sum(a.values()))*total + sum(c*single[i] for i,c in a.items())
        coefficients=[1-F(n*a.get(i,0),mass) for i in range(n)]
        deterministic += mass*variance(coefficients)
    return F(randomized,19800), F(deterministic,19800)


if __name__ == "__main__":
    for stride in (0,37):
        counts, a=allocate(stride)
        for label,loadings in [
            ("mixed signs", [F((57*i)%101-50,51) for i in range(100)]),
            ("common factor", [F(999,1000)]*100),
        ]:
            randomized, deterministic = expected_loss(counts,a,loadings)
            assert randomized == 5000 and 0 <= deterministic <= randomized
            print("stride",stride,label,"randomized risk",randomized,
                  "deterministic risk in thousandths",
                  deterministic.__mul__(1000).__floor__(), deterministic.__mul__(1000).__ceil__())

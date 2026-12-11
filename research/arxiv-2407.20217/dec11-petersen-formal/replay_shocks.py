"""Compare small service networks under exchangeable common-cause outages."""
from fractions import Fraction
from itertools import combinations
from math import comb


def connected_counts(n,edges):
    counts = [0] * (len(edges)+1)
    for bits in range(1 << len(edges)):
        neighbors = [[] for _ in range(n)]
        for i,(a,b) in enumerate(edges):
            if bits & (1 << i):
                neighbors[a].append(b)
                neighbors[b].append(a)
        stack, seen = [0], {0}
        while stack:
            for b in neighbors[stack.pop()]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        if len(seen) == n:
            counts[bits.bit_count()] += 1
    return counts


def service(counts,working_law):
    m = len(counts)-1
    assert sum(working_law.values()) == 1
    return sum(mass * Fraction(counts[k],comb(m,k)) for k,mass in working_law.items())


if __name__ == "__main__":
    complete = list(combinations(range(5),2))
    ring = [(i,(i+1)%5) for i in range(5)]*2
    k5 = connected_counts(5,complete)
    doubled = connected_counts(5,ring)
    law = {10:Fraction(97,100),4:Fraction(3,100)}
    assert k5[4] == 125 and doubled[4] == 80
    assert service(k5,law) == Fraction(1383,1400)
    assert service(doubled,law) == Fraction(687,700)
    print("Five sites, all links up in 97% of windows and four survivors otherwise:",
          "complete",float(service(k5,law)),"doubled ring",float(service(doubled,law)))
    full = set(combinations(range(6),2))
    high = connected_counts(6,sorted(full-{(0,1),(1,2),(2,3),(4,5)}))
    low = connected_counts(6,sorted(full-{(0,1),(1,2),(3,4),(4,5)}))
    # An exchangeable law is a mixture of exact outage counts. Check every basis law.
    for failures in range(12):
        mass = {11-failures:Fraction(1)}
        score = 7*(failures==4)+10*(failures==5)-5*(failures==6)
        assert 2310*(service(high,mass)-service(low,mass)) == score
    print("Six-site selection rule checked against all 12 possible outage totals.")

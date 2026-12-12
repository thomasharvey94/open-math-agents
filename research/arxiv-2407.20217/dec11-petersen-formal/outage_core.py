"""Exact all-terminal outage analysis for connected networks with n+5 links."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import comb, prod


def signatures(n, links):
    """Encode incidence in the six fundamental cycles, including loops."""
    if type(n) is not int or n < 1 or len(links) != n+5:
        raise ValueError("Expected n sites and n+5 links")
    adj = [[] for _ in range(n)]
    for key, (u, v) in links.items():
        if not key or any(type(i) is not int or not 0 <= i < n for i in (u, v)):
            raise ValueError("Invalid site or link")
        adj[u].append((v, key))
        adj[v].append((u, key))
    order = [0]
    parent = {0: None}
    tree = set()
    for u in order:
        for v, key in adj[u]:
            if v not in parent:
                parent[v] = (u, key)
                tree.add(key)
                order.append(v)
    if len(order) != n:
        raise ValueError("Network disconnected with all links up")
    sig, delta = {}, [0]*n
    for j, key in enumerate(k for k in links if k not in tree):
        u, v = links[key]
        sig[key] = 1 << j
        delta[u] ^= sig[key]
        delta[v] ^= sig[key]
    for v in reversed(order[1:]):
        u, key = parent[v]
        sig[key] = delta[v]
        delta[u] ^= delta[v]
    return sig


def independent(rows):
    """Incremental Gaussian elimination over GF(2)."""
    pivots = [0]*6
    for value in rows:
        while value:
            col = value.bit_length()-1
            if not pivots[col]:
                pivots[col] = value
                break
            value ^= pivots[col]
        else:
            return False
    return True


def ceiling(m):
    q, r = divmod(m, 15)
    return 105*q*q + 14*q*r + r*(r-1)//2


def triple_ceiling(m):
    """Largest three-failure count among layouts with a maximal pair count."""
    if m < 15:
        raise ValueError("Need at least fifteen links")
    q, r = divmod(m, 15)
    all_distinct = sum(comb(r, j)*comb(15-r, 3-j)*(q+1)**j*q**(3-j) for j in range(4))
    low, extra = divmod(2*r, 10)
    def star(d):
        return (q+1)**d*q**(3-d)
    return all_distinct - (10-extra)*star(low) - extra*star(low+1)


def long_routes(r):
    """Spread long corridors across the junctions, as in PetersenStars.lean."""
    if r < 5:
        return set(range(10, 10+r))
    if r < 10:
        return set(range(10, 15)) | set([0, 2, 5, 6][:r-5])
    return set(range(r))


def threshold_pass(counts, m, p, order=2):
    """Division-free version of the sufficient high-survival test."""
    if not 0 < p < 1:
        raise ValueError("The reliability comparison requires 0 < p < 1")
    if order not in (2, 3):
        raise ValueError("Only the pair and triple tests are supported")
    a, b = p.numerator, p.denominator-p.numerator
    return sum((comb(m, k)-counts[k])*a**(6-k)*b**(k-order)
               for k in range(order+1, 7)) < a**(6-order)


def analyze(data):
    n, links = data["sites"], data["links"]
    m = len(links)
    sig = signatures(n, links)
    groups = defaultdict(list)
    for i in links:
        groups[sig[i]].append(i)
    bridges = groups.pop(0, [])
    keys = list(groups)
    if len(keys) > 15:
        raise ArithmeticError("Series-class bound violated")
    counts = [0]*7
    for k in range(7):
        for broken in combinations(keys, k):
            if independent(broken):
                counts[k] += prod(len(groups[x]) for x in broken)
    answer = {"sites": n, "links": m, "bridges": bridges,
              "series_classes": list(groups.values()), "connected_counts": counts,
              "good_pairs": counts[2], "possible_pairs": comb(m, 2)}
    if n >= 10:
        answer.update(best_possible_pairs=ceiling(m), shortfall=ceiling(m)-counts[2])
        if counts[2] == ceiling(m):
            answer.update(best_triples_among_pair_optima=triple_ceiling(m),
                          triple_shortfall=triple_ceiling(m)-counts[3])
    if "p" in data:
        p = Fraction(data["p"])
        if not 0 <= p <= 1:
            raise ValueError("Invalid common survival probability")
        a, b = p.numerator, p.denominator-p.numerator
        # With m=6 at one site, the all-down state is also connected.
        num = sum(c*a**(6-k)*b**k for k, c in enumerate(counts))*a**(m-6)
        value = Fraction(num, p.denominator**m)
        answer["availability_decimal"] = float(value)
        if value.numerator.bit_length() < 12000 and value.denominator.bit_length() < 12000:
            answer["availability_exact"] = str(value)
        if n >= 10 and not bridges and 0 < p < 1:
            answer["beats_every_design_with_fewer_good_pairs"] = (
                "certified" if threshold_pass(counts, m, p) else "inconclusive")
            answer["beats_every_pair_tie_with_fewer_good_triples"] = (
                "certified" if threshold_pass(counts, m, p, 3) else "inconclusive")
    results = []
    for failed in data.get("outages", []):
        if not isinstance(failed, list) or len(set(failed)) != len(failed) or not set(failed) <= links.keys():
            raise ValueError("Expected a list of distinct known link names")
        results.append({"failed": failed, "connected": independent(sig[i] for i in failed)})
    answer["outages"] = results
    return answer


def benchmark(n, *, spread=False):
    """One balanced Petersen benchmark. Any r long corridors attain the pair bound."""
    if n < 10:
        raise ValueError("Need at least ten sites")
    edges = ([(i, (i+1)%5) for i in range(5)] +
             [(5+i, 5+(i+2)%5) for i in range(5)] + [(i, i+5) for i in range(5)])
    links = {}
    q, r = divmod(n+5, 15)
    long = long_routes(r) if spread else set(range(r))
    nxt = 10
    for i, (u, v) in enumerate(edges):
        length = q+(i in long)
        for j in range(length):
            end = v if j == length-1 else nxt
            links[f"{i}.{j}"] = (u, end)
            nxt += int(j < length-1)
            u = end
    return {"sites": n, "links": links}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--file", type=argparse.FileType("r", encoding="utf8"))
    source.add_argument("--benchmark", type=int, metavar="SITES")
    source.add_argument("--triple-benchmark", type=int, metavar="SITES")
    parser.add_argument("--p", type=Fraction, help="common independent survival rate")
    parser.add_argument("--emit-input", action="store_true")
    args = parser.parse_args()
    if args.file is not None:
        graph = json.load(args.file, parse_float=str)
    elif args.benchmark is not None:
        graph = benchmark(args.benchmark)
    else:
        graph = benchmark(args.triple_benchmark, spread=True)
    if args.p is not None:
        graph["p"] = str(args.p)
    print(json.dumps(graph if args.emit_input else analyze(graph), indent=2))

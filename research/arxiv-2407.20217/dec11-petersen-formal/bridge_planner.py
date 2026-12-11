"""Rank bridge-to-series moves for small all-terminal networks. Python 3.10+."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from math import prod
import json


def join(parts, edge):
    """Canonical component identifiers are the least vertex in each component."""
    a, b = sorted(parts[v] for v in edge)
    return parts if a == b else tuple(a if x == b else x for x in parts)


def connected(n, links, failed):
    parts = tuple(range(n))
    for label, edge in links.items():
        if label not in failed:
            parts = join(parts, edge)
    return max(parts) == 0


def move(links, e, f):
    u, v = links[e]
    def collapse(x):
        return v if x == u else x
    moved = {i: (collapse(a), collapse(b)) for i, (a, b) in links.items()}
    a, b = moved[f]
    moved[e], moved[f] = (u, a), (u, b)
    return moved


def independent(n, links, bridges, hosts, rates):
    """One forward and one reverse pass on the partition diagram of the core."""
    if rates.keys() != links.keys():
        raise ValueError("Specify one survival probability per label")
    p = {i: Q(x) for i, x in rates.items()}
    if not all(0 <= x <= 1 for x in p.values()):
        raise ValueError("Probabilities must lie in [0,1]")
    start = tuple(range(n))
    for e in bridges:
        start = join(start, links[e])
    layers = [{start: Q(1)}]
    for f in hosts:
        layer = defaultdict(Q)
        for s, w in layers[-1].items():
            # Retain even zero-mass branches for forced outages at p=1.
            layer[s] += (1-p[f])*w
            layer[join(s, links[f])] += p[f]*w
        layers.append(layer)
    future = {s: Q(max(s) == 0) for s in layers[-1]}
    score = {}
    for f, layer in reversed(list(zip(hosts, layers[:-1]))):
        forced_down = sum(w*future[s] for s, w in layer.items())
        score[f] = p[f]*forced_down
        future = {s: (1-p[f])*future[s] + p[f]*future[join(s, links[f])] for s in layer}
    base = prod((p[i] for i in bridges), start=Q(1))*future[start]
    # Prefix and suffix products avoid division, even for failed bridges.
    prefix = [Q(1)]
    for i in bridges:
        prefix.append(prefix[-1]*p[i])
    gains = {}
    suffix = Q(1)
    for k in reversed(range(len(bridges))):
        e = bridges[k]
        factor = (1-p[e])*prefix[k]*suffix
        for f in hosts:
            gains[e, f] = factor*score[f]
        suffix *= p[e]
    return base, gains


def empirical(n, links, bridges, hosts, scenarios):
    """Each record gives failed physical labels and a nonnegative frequency."""
    base = total = Q(0)
    gains = {(e, f): Q(0) for e in bridges for f in hosts}
    for record in scenarios:
        failed, w = record["failed"], Q(record["weight"])
        if (not isinstance(failed, list) or len(set(failed)) != len(failed)
                or not set(failed) <= links.keys() or w < 0):
            raise ValueError("Invalid failure list or weight")
        failed = set(failed)
        total += w
        lost = failed.intersection(bridges)
        if not lost:
            if connected(n, links, failed):
                base += w
        elif len(lost) == 1:
            e = lost.pop()
            for f in hosts:
                if f not in failed and connected(n, links, (failed-{e}) | {f}):
                    gains[e, f] += w
    if not total:
        raise ValueError("Scenario weights must have positive sum")
    return base/total, {k: w/total for k, w in gains.items()}


def plan(data):
    n, links = data["sites"], data["links"]
    if type(n) is not int or n < 1 or not isinstance(links, dict):
        raise ValueError("Expected a positive site count and a map of labeled links")
    for key, edge in links.items():
        if (not key or len(edge) != 2 or
                any(type(x) is not int or not 0 <= x < n for x in edge)):
            raise ValueError("Invalid link name or site number")
    if not connected(n, links, set()):
        raise ValueError("The starting network must be connected")
    bridges = sorted(i for i in links if not connected(n, links, {i}))
    hosts = sorted(links.keys() - set(bridges))
    if ("survival" in data) == ("scenarios" in data):
        raise ValueError("Provide either survival or scenarios")
    if "survival" in data:
        base, gains = independent(n, links, bridges, hosts, data["survival"])
    else:
        base, gains = empirical(n, links, bridges, hosts, data["scenarios"])
    ranking = sorted(gains, key=lambda pair: (-gains[pair], pair))
    totals = {f: sum(gains[e, f] for e in bridges) for f in hosts} if bridges else {}
    ordered = sorted(totals, key=lambda f: (-totals[f], f))
    batch = None
    if ordered:
        batch = links
        for e in bridges:
            batch = move(batch, e, ordered[0])
    return {"bridges": bridges, "baseline": base,
            "moves": [{"bridge": e, "host": f, "gain": gains[e, f],
                       "availability": base+gains[e, f]} for e, f in ranking],
            "first_layout": move(links, *ranking[0]) if ranking else None,
            "all_bridges": [{"host": f, "gain": totals[f],
                             "availability": base+totals[f]} for f in ordered],
            "first_shared_layout": batch}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=argparse.FileType("r", encoding="utf8"))
    args = parser.parse_args()
    print(json.dumps(plan(json.load(args.network, parse_float=Q)), default=str, indent=2))

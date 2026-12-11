"""Independent exhaustive checks for the small-network planner."""
import json
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from random import Random
from bridge_planner import move, plan


def flood(n, links, failed):
    adj = [set() for _ in range(n)]
    for key, (a, b) in links.items():
        if key not in failed:
            adj[a].add(b)
            adj[b].add(a)
    seen, stack = {0}, [0]
    while stack:
        new = adj[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    return len(seen) == n


def verify(data):
    n, links = data["sites"], data["links"]
    result = plan(data)
    if "survival" in data:
        p = {i: Q(x) for i, x in data["survival"].items()}
        def weight(s):
            return prod((1-v if i in s else v for i, v in p.items()), start=Q(1))
    else:
        records = data["scenarios"]
        def weight(s):
            return sum(Q(r["weight"]) for r in records if set(r["failed"]) == s)
    states = []
    for bits in product((0, 1), repeat=len(links)):
        failed = {i for i, b in zip(links, bits) if b}
        states.append((failed, weight(failed), flood(n, links, failed)))
    total = sum(w for _, w, _ in states)
    base = sum(w for _, w, ok in states if ok)/total
    assert base == result["baseline"]
    bridges = {i for i in links if not flood(n, links, {i})}
    hosts = links.keys()-bridges
    assert set(result["bridges"]) == bridges
    direct = []
    for e, f in product(bridges, hosts):
        new = move(links, e, f)
        value = Q(0)
        assert {i for i in links if not flood(n, new, {i})} == bridges-{e}
        for failed, w, ok in states:
            now = flood(n, new, failed)
            assert now or not ok
            assert (now and not ok) == (e in failed and f not in failed and
                    flood(n, links, (failed-{e}) | {f}))
            value += w*now
        direct.append((e, f, value/total-base, value/total))
    direct.sort(key=lambda x: (-x[2], x[0], x[1]))
    assert direct == [(r["bridge"], r["host"], r["gain"], r["availability"])
                      for r in result["moves"]]
    assert result["first_layout"] == (move(links, *direct[0][:2]) if direct else None)
    totals = []
    if bridges:
        for f in hosts:
            new = links
            for e in sorted(bridges):
                new = move(new, e, f)
            assert all(flood(n, new, {i}) for i in links)
            value = Q(0)
            for failed, w, old in states:
                now = flood(n, new, failed)
                rescued = any(e in failed and f not in failed and
                              flood(n, links, (failed-{e}) | {f}) for e in bridges)
                assert now == (old or rescued)
                value += w*now
            totals.append((f, value/total-base, value/total))
    totals.sort(key=lambda x: (-x[1], x[0]))
    assert totals == [(r["host"], r["gain"], r["availability"]) for r in result["all_bridges"]]
    if totals:
        chosen = result["first_shared_layout"]
        assert sum(w for s, w, _ in states if flood(n, chosen, s))/total == totals[0][2]
    else:
        assert result["first_shared_layout"] is None
    return (len(direct)+len(totals))*len(states)


def main():
    rng = Random(240720217)
    inputs = [json.loads(Path(__file__).with_name(f"bridge-{key}.json").read_text())
              for key in ("independent", "joint")]
    first, second = inputs
    scenarios = second["scenarios"]
    assert first["links"] == second["links"]
    assert sum(r["weight"] for r in scenarios) == 100
    for i, p in first["survival"].items():
        assert sum(r["weight"] for r in scenarios if i not in r["failed"]) == 100*Q(p)
    for d in inputs:
        result = plan(d)
        print(result["baseline"], result["moves"][0], result["all_bridges"][0])
    for _ in range(140):
        n = rng.randint(1, 6)
        edges = [(i, rng.randrange(i)) for i in range(1, n)]
        edges.extend((rng.randrange(n), rng.randrange(n)) for _ in range(rng.randint(0, 4)))
        links = {str(i): edge for i, edge in enumerate(edges)}
        inputs.append(dict(sites=n, links=links,
                           survival={i: Q(rng.randint(0, 5), 5) for i in links}))
        inputs.append(dict(sites=n, links=links, scenarios=[
            {"failed": [i for i in links if rng.randrange(4) == 0], "weight": k}
            for k in range(10)]))
    count = sum(map(verify, inputs))
    print(f"{len(inputs)} inputs passed, {count:,} candidate-state comparisons")


if __name__ == "__main__":
    main()

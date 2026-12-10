"""Search for a paired April 23 Q10 street witness from the published pair."""

import argparse
from collections import Counter
import heapq
import json
from pathlib import Path
from random import Random
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from capacity_routes import consolidate, instances
from shift_search import load_levels, local_search, search
from street_metric import load_metric
from two_trucks import SHIFT_UNITS, check_pair, duration, requests


DAY = "2024-04-23"
CAP = 10


def pairs(routes, dist, depot):
    """Move matched bikes between trucks without changing global station balances."""
    for sender in (0, 1):
        origin, receiving = routes[sender], routes[1 - sender]
        loads = load_levels(receiving)
        nodes = [depot, *(i for i, _ in receiving), depot]
        batches = {(p, d, q) for mode in (False, True) for p, d, n in requests(origin, mode)
                   for q in (1, n // 2, n) if q}
        for take, give, q in sorted(batches):
            p, d = origin[take][0], origin[give][0]
            insertions = []
            for a, load in enumerate(loads):
                maximum = load
                for b in range(a, len(loads)):
                    maximum = max(maximum, loads[b])
                    if maximum + q > CAP:
                        break
                    if a == b:
                        delta = dist[nodes[a]][p] + dist[p][d] + dist[d][nodes[a + 1]]
                        delta -= dist[nodes[a]][nodes[a + 1]]
                        new_stops = 2 - (nodes[a] == p) - (nodes[a + 1] == d)
                    else:
                        delta = dist[nodes[a]][p] + dist[p][nodes[a + 1]] - dist[nodes[a]][nodes[a + 1]]
                        delta += dist[nodes[b]][d] + dist[d][nodes[b + 1]] - dist[nodes[b]][nodes[b + 1]]
                        new_stops = 2 - (p in nodes[a:a + 2]) - (d in nodes[b:b + 2])
                    insertions.append((delta + 500 * new_stops, a, b))
            old = list(origin)
            old[take] = p, old[take][1] - q
            old[give] = d, old[give][1] + q
            old = tuple(consolidate((i, v) for i, v in old if v))
            for _, a, b in heapq.nsmallest(4, insertions):
                new = tuple(consolidate([*receiving[:a], (p, q), *receiving[a:b],
                                         (d, -q), *receiving[b:]]))
                yield old, new


def optimize(info, routes):
    _, names, _, net, depot, dist, _ = info

    def named(pair):
        return [[[names[i], q] for i, q in r] for r in pair]

    def score(pair):
        times = [duration(r, dist, depot) for r in pair]
        return max(times), sum(times)

    def polish(route, seed, restarts, kicks):
        sub = Counter()
        for i, q in route:
            sub[i] += q
        vector = [sub[i] for i in range(len(net))]
        return tuple(search(vector, dist, depot, CAP, route, Random(seed), restarts, 8, kicks))

    routes = tuple(tuple(r) for r in routes)
    improved = (polish(routes[0], 4523, 2000, 950), polish(routes[1], 4524, 2000, 950))
    beam = sorted(set((routes, improved)), key=lambda pair: (score(pair), pair))
    best = beam[0]
    visited = set(beam)
    for depth in range(10):
        trials = set()
        for pair in beam:
            options = set(pairs(pair, dist, depot)) - visited
            for move in heapq.nsmallest(40, options, key=lambda pair: (score(pair), pair)):
                visited.add(move)
                better = tuple(tuple(local_search(r, dist, depot, CAP)) for r in move)
                trials.add(better)
        if not trials:
            break
        beam = sorted(trials, key=lambda pair: (score(pair), pair))[:7]
        if score(beam[0]) < score(best):
            best = beam[0]
        print(depth, [duration(r, dist, depot) / 90000 for r in best], flush=True)
        if score(best)[0] <= SHIFT_UNITS:
            break
        if depth in (1, 3, 5, 7, 9):
            for pair in beam[:2]:
                candidate = tuple(polish(r, 36272 + depth * 2 + i, 220, 160)
                                  for i, r in enumerate(pair))
                if score(candidate) < score(best):
                    best = candidate
                beam.append(candidate)
    result = named(best)
    assert check_pair(result, info, CAP) == score(best)[0]
    return result, score(best)[0]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("street", type=Path)
    p.add_argument("paired_witnesses", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    info = next(row for row in instances(args.archive, load_metric(args.street)) if row[0] == DAY)
    names = info[1]
    with ZipFile(args.paired_witnesses) as archive:
        previous = json.loads(archive.read(DAY + ".json"))[str(CAP)]
    routes = [[(names.index(i), q) for i, q in r] for r in previous]
    output, units = optimize(info, routes)
    print(f"Verified maximum {units / 90000:.6f} hours", flush=True)
    if units <= SHIFT_UNITS:
        args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf8")

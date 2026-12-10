"""Improve and audit the two 20-bike Citi Bike shift benchmark instances.

Pass the original JC-202404.zip, the baseline route-cuts directory, and the
destination JSON path. Times use the benchmark's projected distances and
constant travel and service rates.
"""

import argparse
from collections import defaultdict
import heapq
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from capacity_routes import audit_route, consolidate, greedy, improve, instances, route_cost


TARGET_DATES = ("2024-04-26", "2024-04-29")
SHIFT_SECONDS = 8 * 3600
STOP_SECONDS = 120
BIKE_SECONDS = 60
STOP_METRES = 500


def route_score(events, dist, depot):
    return route_cost(events, dist, depot) + STOP_METRES * len(events)


def construct(net, dist, depot, capacity, rng):
    """Generate alternate lot sizes and starting visits using a seeded search."""
    remaining = list(net)
    current = depot
    load = 0
    events = []
    exponent = rng.uniform(0, 0.9)
    penalty = rng.choice((0, 100, 250, 500, 850, 1400))
    jitter = rng.choice((0.1, 0.25, 0.45, 0.75))
    balanced = rng.choice((-1, 0, 0, 1))
    while any(remaining):
        choices = []
        for station, need in enumerate(remaining):
            if not need:
                continue
            positive = need > 0
            space = capacity - load if positive else load
            amount = min(abs(need), space)
            if not amount:
                continue
            split_cost = penalty if amount < abs(need) <= capacity else 0
            signed = amount if positive else -amount
            distance = dist[current][station]
            score = (distance + 80) / amount ** exponent + split_cost
            score *= 1 + jitter * rng.random()
            score += balanced * 10 * abs(load + signed - capacity / 2)
            choices.append((score, station, signed))
        _, station, quantity = min(choices)
        events.append((station, quantity))
        load += quantity
        remaining[station] -= quantity
        current = station
    return events


def merge_visits(events, capacity):
    """Eliminate repeated visits when a full lot can move across spare capacity."""
    events = list(events)
    while True:
        levels = [0]
        for _, quantity in events:
            levels.append(levels[-1] + quantity)
        move = None
        for i, (station, first) in enumerate(events):
            for j in range(i + 1, len(events)):
                other, last = events[j]
                if station != other:
                    continue
                low, high = min(levels[i + 1:j + 1]), max(levels[i + 1:j + 1])
                if 0 <= low - first and high - first <= capacity:
                    move = i, j
                    break
                if 0 <= low + last and high + last <= capacity:
                    move = j, i
                    break
            if move is not None:
                break
        if move is None:
            return events
        source, destination = move
        station, quantity = events[source]
        events[destination] = (station, events[destination][1] + quantity)
        del events[source]
        events = consolidate(events)


def local_search(events, dist, depot, capacity):
    events = improve(merge_visits(events, capacity), dist, depot, capacity, STOP_METRES)
    return merge_visits(events, capacity)


def load_levels(events):
    levels = [0]
    for _, quantity in events:
        levels.append(levels[-1] + quantity)
    return levels


def perturb(events, capacity, rng):
    """Propose capacity-feasible block relocations and shifts of split quantities."""
    events = list(events)
    for _ in range(3):
        levels = load_levels(events)
        size = len(events)
        if size < 3:
            break
        pairs = [(i, j) for i, (node, _) in enumerate(events)
                 for j in range(i + 1, size) if events[j][0] == node]
        rng.shuffle(pairs)
        for i, j in pairs:
            left, right = events[i][1], events[j][1]
            low, high = min(levels[i + 1:j + 1]), max(levels[i + 1:j + 1])
            lo = max(min(-left, right), -low)
            hi = min(max(-left, right), capacity - high)
            shift = rng.choice((lo, hi))
            if shift:
                events[i] = (events[i][0], left + shift)
                events[j] = (events[j][0], right - shift)
                events = consolidate((node, q) for node, q in events if q)
                break
        for _ in range(70):
            size = len(events)
            i = rng.randrange(size)
            j = rng.randrange(i + 1, min(i + 10, size) + 1)
            k = rng.randrange(size + 1)
            if k < i:
                reordered = events[:k] + events[i:j] + events[k:i] + events[j:]
            elif k > j:
                reordered = events[:i] + events[j:k] + events[i:j] + events[k:]
            else:
                continue
            new_loads = load_levels(reordered)
            if min(new_loads) >= 0 and max(new_loads) <= capacity:
                events = consolidate(reordered)
                break
    return events


def reorder_window(window, start, finish, load, dist, capacity):
    """Solve a contiguous fixed-lot subroute exactly by subset dynamic programming."""
    width = len(window)
    full = (1 << width) - 1
    nodes = [station for station, _ in window]
    quantities = [quantity for _, quantity in window]

    def edge(a, b):
        return dist[a][b] + STOP_METRES * (a != b)

    first = [edge(start, b) for b in nodes]
    final = [edge(a, finish) for a in nodes]
    inside = [[edge(a, b) for b in nodes] for a in nodes]
    # mask determines the intermediate load. Last determines the travel cost.
    loads = [load] * (full + 1)
    states = [{} for _ in range(full + 1)]
    for mask in range(1, full + 1):
        bit = mask & -mask
        last = bit.bit_length() - 1
        loads[mask] = loads[mask ^ bit] + quantities[last]
        if not 0 <= loads[mask] <= capacity:
            continue
        if mask == bit:
            states[mask][last] = (first[last], -1)
            continue
        bits = mask
        while bits:
            bit = bits & -bits
            bits ^= bit
            last = bit.bit_length() - 1
            previous = states[mask ^ bit]
            if previous:
                states[mask][last] = min((cost + inside[i][last], i)
                                         for i, (cost, _) in previous.items())
    original_cost = first[0] + sum(inside[i][i + 1] for i in range(width - 1)) + final[-1]
    best_cost, last = min((cost + final[i], i) for i, (cost, _) in states[full].items())
    if best_cost >= original_cost:
        return window
    order = []
    mask = full
    while mask:
        order.append(window[last])
        _, previous = states[mask][last]
        mask ^= 1 << last
        last = previous
    return order[::-1]


def refine_windows(events, dist, depot, capacity, width):
    events = list(events)
    width = min(width, len(events))
    load = 0
    for i in range(len(events) - width + 1):
        end = i + width
        start_node = events[i - 1][0] if i else depot
        finish_node = events[end][0] if end < len(events) else depot
        events[i:end] = reorder_window(events[i:end], start_node, finish_node, load, dist, capacity)
        load += events[i][1]
    return local_search(consolidate(events), dist, depot, capacity)


def seconds_numerator(distance, stops, bikes):
    """Time in twenty-fifths of a second under the 15 km/h replay model."""
    return 6 * distance + 25 * (STOP_SECONDS * stops + BIKE_SECONDS * bikes)


def search(net, dist, depot, capacity, baseline, rng, restarts, window_width, kicks):
    shortlist = []
    reverse_dist = list(zip(*dist))
    for trial in range(restarts):
        backward = trial % 2
        need = [-v for v in net] if backward else net
        edges = reverse_dist if backward else dist
        route = construct(need, edges, depot, capacity, rng)
        if backward:
            route = [(i, -q) for i, q in reversed(route)]
        score = route_score(route, dist, depot)
        shortlist.append((score, trial, route))

    candidates = [baseline]
    short = heapq.nsmallest(45, shortlist)
    if restarts > 720:
        short.extend(heapq.nsmallest(45, shortlist[:720]))
    for route in dict.fromkeys(tuple(candidate) for _, _, candidate in short):
        candidates.append(local_search(route, dist, depot, capacity))
    key = lambda route: (route_score(route, dist, depot), route)
    if window_width:
        original = sorted({tuple(route) for route in candidates}, key=key)
        for route in original[:6]:
            if route:
                candidates.append(refine_windows(route, dist, depot, capacity, window_width))
    elite = sorted({tuple(route) for route in candidates}, key=key)[:12]
    seen = set(elite)
    bikes = sum(v for v in net if v > 0)
    for _ in range(kicks):
        best = elite[0]
        if seconds_numerator(route_cost(best, dist, depot), len(best), bikes) <= 25 * SHIFT_SECONDS:
            break
        start = rng.choice(elite)
        trial = tuple(local_search(perturb(start, capacity, rng), dist, depot, capacity))
        if trial not in seen:
            seen.add(trial)
            elite = sorted([*elite, trial], key=key)[:12]
    return elite[0]


def initial_route(cuts, day, names, net, dist, depot, capacity):
    path = cuts / f"{day}.json"
    if path.is_file():
        prior = json.loads(path.read_text(encoding="utf8"))
        if prior["stations"] != names:
            raise ValueError(f"different stations in baseline for {day}")
        stored = prior["routes"].get(str(capacity))
        if stored is not None:
            indices = {name: i for i, name in enumerate(names)}
            return [(indices[name], quantity) for name, quantity in stored["time_plan"]]
    return greedy(net, dist, depot, capacity, exponent=0.35, fill=1)


def solve(archive, cuts, cases, seed, restarts, street=None, window_width=0, kicks=0):
    by_date = defaultdict(set)
    for day, capacity in cases:
        by_date[day].add(capacity)
    results = []
    for day, names, _, net, depot, dist, _ in instances(archive, street):
        for capacity in sorted(by_date.pop(day, ())):
            baseline = initial_route(cuts, day, names, net, dist, depot, capacity)
            rng = Random(seed + int(day[-2:]))
            route = search(net, dist, depot, capacity, baseline, rng, restarts, window_width, kicks)
            bikes = sum(v for v in net if v > 0)
            old_distance = audit_route(baseline, net, dist, depot, capacity)
            distance = audit_route(route, net, dist, depot, capacity)
            before = seconds_numerator(old_distance, len(baseline), bikes)
            after = seconds_numerator(distance, len(route), bikes)
            assert after <= before
            results.append({
                "day": day, "capacity": capacity, "bikes": bikes,
                "prior_distance_m": old_distance, "prior_stops": len(baseline),
                "prior_time_numerator": before, "distance_m": distance, "stops": len(route),
                "time_numerator": after, "time_denominator": 25,
                "fits_eight_hours": after <= 25 * SHIFT_SECONDS,
                "route": [[names[i], quantity] for i, quantity in route],
            })
            print(f"{day} Q{capacity}: {distance} m, {len(route)} stops, "
                  f"{after / (25 * 3600):.6f} h (was {before / (25 * 3600):.6f} h)",
                  flush=True)
    missing = set(by_date)
    if missing:
        raise ValueError(f"dates absent from benchmark: {', '.join(sorted(missing))}")
    return results


def parse_case(text):
    try:
        day, capacity = text.split(":")
        capacity = int(capacity)
        if capacity > 0 and day:
            return day, capacity
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("use YYYY-MM-DD:CAPACITY with positive capacity")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("cuts", type=Path)
    parser.add_argument("output", type=Path)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--dates", nargs="+", default=TARGET_DATES, metavar="YYYY-MM-DD")
    choices.add_argument("--cases", nargs="+", type=parse_case, metavar="YYYY-MM-DD:CAPACITY")
    parser.add_argument("--capacity", type=int, default=20)
    parser.add_argument("--street-matrix", type=Path)
    parser.add_argument("--seed", type=int, default=352)
    parser.add_argument("--restarts", type=int, default=240)
    parser.add_argument("--window-width", type=int, choices=(0, *range(2, 12)), default=0,
                        help="optional exact reorder of contiguous groups of this size")
    parser.add_argument("--kicks", type=int, default=0,
                        help="further capacity-feasible perturbations of the shortest routes")
    args = parser.parse_args()
    if args.capacity < 1:
        parser.error("--capacity must be positive")
    if min(args.restarts, args.kicks) < 0:
        parser.error("--restarts and --kicks must be nonnegative")
    street = None
    if args.street_matrix is not None:
        from street_metric import load_metric

        street = load_metric(args.street_matrix)
    cases = args.cases or [(day, args.capacity) for day in args.dates]
    results = solve(args.archive, args.cuts, cases, args.seed, args.restarts, street,
                    args.window_width, args.kicks)
    metric = "supplied street matrix" if street is not None else "projected station distances"
    envelope = {"metric": metric, "seed": args.seed, "restarts": args.restarts,
                "window_width": args.window_width, "kicks": args.kicks, "plans": results}
    args.output.write_text(json.dumps(envelope, indent=2) + "\n", encoding="utf8")

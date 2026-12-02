"""Exact, one-carrier rearrangement with one optional temporary shelf per item.

Pass a finite distance matrix, original/temporary/destination shelf indexes,
item sizes, capacities, and integer or rational objective weights. The return
value is (minimum cost, [(item, source, destination), ...]), or None when
there is no feasible schedule. A free start makes the first pickup free.
"""
from heapq import heappop, heappush
from itertools import count


def shortest_schedule(distance, initial, temporary, target, sizes, capacity,
                      step_weight=1, distance_weight=1, start=None, finish=None):
    initial, target = tuple(initial), tuple(target)
    shelves, items = len(capacity), len(initial)
    if any(len(row) != shelves for row in distance) or len(distance) != shelves:
        raise ValueError("distance must be a square shelf-to-shelf matrix")
    if len(target) != items or len(temporary) != items or len(sizes) != items:
        raise ValueError("each article requires a size and its three allowed shelves")
    if min(step_weight, distance_weight) < 0 or any(d < 0 for row in distance for d in row):
        raise ValueError("costs must be nonnegative")
    if any(c < 0 for c in capacity) or any(s < 0 for s in sizes):
        raise ValueError("sizes and capacities must be nonnegative")
    choices = [tuple(dict.fromkeys(sites)) for sites in zip(initial, temporary, target)]
    if any(not 0 <= loc < shelves for sites in choices for loc in sites):
        raise ValueError("an article names an unknown shelf")
    if any(loc is not None and not 0 <= loc < shelves for loc in (start, finish)):
        raise ValueError("unknown mover endpoint")

    def occupancy(layout):
        used = [0] * shelves
        for shelf, size in zip(layout, sizes):
            used[shelf] += size
        return used

    if any(u > c for layout in (initial, target)
           for u, c in zip(occupancy(layout), capacity)):
        return None

    state = (initial, start)
    queue = []
    serial = count()
    best = {state: 0}
    previous = {}
    heappush(queue, (0, next(serial), state))
    terminal = object()
    while queue:
        cost, _, state = heappop(queue)
        if cost != best[state]:
            continue
        if state is terminal:
            route = []
            while state in previous:
                state, move = previous[state]
                if move is not None:
                    route.append(move)
            return cost, route[::-1]
        layout, position = state
        if layout == target:
            remaining = 0 if finish is None or position is None else distance[position][finish]
            value = cost + distance_weight * remaining
            if terminal not in best or value < best[terminal]:
                best[terminal] = value
                previous[terminal] = state, None
                heappush(queue, (value, next(serial), terminal))
        used = occupancy(layout)
        for i, source in enumerate(layout):
            empty = 0 if position is None else distance[position][source]
            for dest in choices[i]:
                if dest == source or used[dest] + sizes[i] > capacity[dest]:
                    continue
                value = cost + step_weight + distance_weight * (empty + distance[source][dest])
                new = layout[:i] + (dest,) + layout[i + 1:], dest
                if new in best and best[new] <= value:
                    continue
                best[new] = value
                previous[new] = state, (i, source, dest)
                heappush(queue, (value, next(serial), new))
    return None

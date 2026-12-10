"""Independently enumerate the five-site example using exhaustive spanning trees."""

from itertools import combinations, permutations


def distance(u, v):
    if u == v:
        return 0
    if u < 3 and v < 3:
        return 3
    if u >= 3 and v >= 3:
        return 1
    return 10


def tree_weights(sites):
    for edges in combinations(combinations(sites, 2), len(sites) - 1):
        reached = {sites[0]}
        for _ in range(len(sites) - 1):
            for u, v in edges:
                if u in reached or v in reached:
                    reached.update((u, v))
        if len(reached) == len(sites):
            yield sum(distance(u, v) for u, v in edges)


def separation(sites):
    return sum(distance(u, v) for u, v in combinations(sites, 2))


def greedy(order, universe):
    if distance(*order[:2]) != max(distance(u, v) for u, v in combinations(universe, 2)):
        return False
    for index in range(2, len(order)):
        chosen = order[:index]
        def gain(vertex):
            return sum(distance(u, vertex) for u in chosen)
        if gain(order[index]) < max(gain(v) for v in universe if v not in chosen):
            return False
    return True


if __name__ == "__main__":
    sites = tuple(range(5))
    for u in sites:
        for v in sites:
            for w in sites:
                assert distance(u, w) <= max(distance(u, v), distance(v, w))
    values = {}
    for selected in combinations(sites, 4):
        weights = list(tree_weights(selected))
        assert len(weights) == 16
        values[selected] = min(weights), separation(selected)
        print(selected, *values[selected])
    outputs = {tuple(sorted(s)) for s in permutations(sites, 4) if greedy(s, sites)}
    assert len(outputs) == 3
    assert {values[s] for s in outputs} == {(14, 44)}
    assert set(values.values()) == {(16, 39), (14, 44)}
    print("All greedy tie choices yield MST 14 and separation 44.")

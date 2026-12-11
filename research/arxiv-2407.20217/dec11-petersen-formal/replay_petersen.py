"""Exhaust all surviving graphs using ordinary adjacency-list traversal."""

from collections import Counter
from itertools import combinations
from math import comb


def petersen():
    # Match the two Boolean layers and three edge labels of the upstream statement.
    for layer, stride in ((0, 1), (5, 2)):
        for i in range(5):
            yield layer + i, layer + (i + stride) % 5
    yield from ((i, 5 + i) for i in range(5))


def connected(edges, deleted):
    adj = [[] for _ in range(10)]
    for i, (u, v) in enumerate(edges):
        if i not in deleted:
            adj[u].append(v)
            adj[v].append(u)
    visited = {0}
    pending = [0]
    while pending:
        v = pending.pop()
        for u in adj[v]:
            if u not in visited:
                visited.add(u)
                pending.append(u)
    return len(visited) == 10


def main():
    edges = tuple(petersen())
    counts = Counter()
    for k in range(16):
        for deletion in combinations(range(15), k):
            counts[k, connected(edges, set(deletion))] += 1
        assert counts[k, False] + counts[k, True] == comb(15, k)
    result = [counts[k, True] for k in range(16)]
    assert result == [1, 15, 105, 445, 1230, 2172, 2000] + [0] * 9
    assert sum(counts.values()) == 32768
    print("Connected outcomes by number of deletions:", result)
    print(sum(result), "connected cases in", sum(counts.values()), "labeled outcomes")


if __name__ == "__main__":
    main()

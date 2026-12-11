"""Count connected physical states after explicitly contracting each template."""
from itertools import combinations

from contraction_data import EDGES, ZERO, records


def count(zero):
    labels = records(zero)[1]
    physical = [(labels[u], labels[v]) for j, (u, v) in enumerate(EDGES) if j not in zero]
    n = max(labels) + 1
    row = []
    for k in range(7):
        connected = 0
        for kept in combinations(physical, len(physical)-k):
            adj = [[] for _ in range(n)]
            for u, v in kept:
                adj[u].append(v)
                adj[v].append(u)
            visited = {0}
            queue = [0]
            for v in queue:
                for u in adj[v]:
                    if u not in visited:
                        visited.add(u)
                        queue.append(u)
            connected += len(visited) == n
        row.append(connected)
    return n, len(physical), row


if __name__ == "__main__":
    expected = [
        [1,6,15,20,15,6,1], [1,7,21,35,35,21,7], [1,8,28,56,70,54,21],
        [1,9,36,84,124,113,51], [1,10,45,120,205,222,125],
        [1,11,55,163,310,370,224], [1,11,55,163,309,368,225],
        [1,12,66,216,456,612,432], [1,13,78,280,648,948,720],
        [1,14,91,356,902,1448,1200],
    ]
    for template, (zero, target) in enumerate(zip(ZERO, expected, strict=True)):
        n, m, result = count(zero)
        assert m == n + 5 and result == target
        print(template, n, m, result)

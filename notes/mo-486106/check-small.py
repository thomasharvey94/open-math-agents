"""Exhaustively compare Boolean-matrix witnesses over F_2 with independent sets."""
from itertools import combinations, product


def check(n, r):
    edges = list(combinations(range(n), 2))
    graph_count = 1 << len(edges)
    feasible = set()
    masks = list(product(range(1 << n), repeat=r))
    identity = sum(1 << (r*i+i) for i in range(r))
    for x in masks:
        for y in masks:
            identity_image = sum(
                (((u & v).bit_count() & 1) << (r*k+l))
                for k, u in enumerate(x) for l, v in enumerate(y)
            )
            if identity_image not in (0, identity):
                continue
            compatible = 0
            hits_identity = 0
            for p, (i, j) in enumerate(edges):
                images = [
                    sum((((u >> a) & (v >> b) & 1) << (r*k+l))
                        for k, u in enumerate(x) for l, v in enumerate(y))
                    for a, b in [(i, j), (j, i)]
                ]
                if all(c in (0, identity) for c in images):
                    compatible |= 1 << p
                if identity in images:
                    hits_identity |= 1 << p
            graph = compatible
            while True:
                if identity_image == identity or graph & hits_identity:
                    feasible.add(graph)
                if graph == 0:
                    break
                graph = (graph - 1) & compatible
    independent = {
        graph for graph in range(graph_count)
        if any(all(not (graph & (1 << p)) or i not in s or j not in s
                   for p, (i, j) in enumerate(edges))
               for s in combinations(range(n), r))
    }
    assert feasible == independent
    print(f"n={n}, r={r}: {len(masks)**2} witness pairs, "
          f"{len(feasible)} feasible graphs out of {graph_count}")


if __name__ == "__main__":
    for dims in [(2, 2), (3, 2), (3, 3), (4, 2)]:
        check(*dims)

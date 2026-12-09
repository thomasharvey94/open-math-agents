"""A repeat-query example on Zachary's karate club graph from NetworkX."""

from fractions import Fraction
from time import perf_counter

from sparse_absorption import SparseAbsorption


def karate_columns():
    from networkx import karate_club_graph

    graph = karate_club_graph()
    columns = []
    for source in range(len(graph)):
        capture = Fraction(1, 2) if source in (0, 33) else Fraction(0)
        column = {target: (1 - capture) / len(graph[source]) for target in graph[source]}
        column[source] = capture
        columns.append(column)
    return columns


def main():
    columns = karate_columns()
    engine = SparseAbsorption(columns)
    print(f"{len(columns)} vertices and {sum(len(c) for c in engine.transitions)} directed edges")
    tolerance = Fraction(1, 10**8)
    for source in (4, 9, 24):
        start = perf_counter()
        out = engine.apply({source: 1}, tolerance)
        elapsed = perf_counter() - start
        print(f"Source {source:2}. Endpoints 0 and 33  "
              f"{float(out.values[0]):.10f}, {float(out.values[33]):.10f}. "
              f"certified l1 error <= {float(tolerance):.1e}, "
              f"{out.edge_updates} edge updates, {elapsed:.3f} s.")


if __name__ == "__main__":
    main()

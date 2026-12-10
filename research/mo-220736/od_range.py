"""Sharp origin–destination counts conditional on integral time-expanded traffic flows."""
from collections import Counter
from itertools import product
from random import Random

import networkx as nx


def decompose(counts, source, sink):
    """Split a nonnegative integral acyclic flow into weighted paths."""
    graph = nx.DiGraph()
    for (u, v), count in counts.items():
        if count:
            graph.add_edge(u, v, count=count)
    paths = []
    while source in graph and graph.out_degree(source):
        path = [source]
        while path[-1] != sink:
            path.append(next(iter(graph.successors(path[-1]))))
        edges = list(zip(path, path[1:]))
        multiplicity = min(graph[u][v]["count"] for u, v in edges)
        paths.append((tuple(path), multiplicity))
        for u, v in edges:
            graph[u][v]["count"] -= multiplicity
            if not graph[u][v]["count"]:
                graph.remove_edge(u, v)
    assert graph.number_of_edges() == 0
    return paths


class ODRange:
    def __init__(self, counts, source, sink, origins, destinations):
        self.counts = dict(counts)
        self.source, self.sink = source, sink
        self.origins, self.destinations = set(origins), set(destinations)
        graph = nx.DiGraph()
        graph.add_nodes_from([source, sink])
        for (u, v), n in self.counts.items():
            if not isinstance(n, int) or n < 0:
                raise ValueError("Each edge needs a nonnegative integer flow")
            if n:
                graph.add_edge(u, v, capacity=n)
        if (source == sink or not nx.is_directed_acyclic_graph(graph)
                or graph.in_degree(source) or graph.out_degree(sink)
                or graph.has_edge(source, sink)):
            raise ValueError("Expected an acyclic flow with separate trip starts and ends")
        for u in set(graph) - {source, sink}:
            if graph.in_degree(u, weight="capacity") != graph.out_degree(u, weight="capacity"):
                raise ValueError(f"Nonconservative counts at {u}")
        self.graph = graph
        self.ends = set(graph.predecessors(sink))
        self.q = sum(n for (u, v), n in self.counts.items() if u == source and v in self.origins)

    def network(self, ends):
        g = self.graph.copy()
        g.remove_edges_from((self.source, u) for u in set(g.successors(self.source)) - self.origins)
        g.remove_edges_from((u, self.sink) for u in self.ends - ends)
        return g

    def maximum(self, ends):
        g = self.network(ends)
        value, flow = nx.maximum_flow(g, self.source, self.sink)
        cut_value, (left, right) = nx.minimum_cut(g, self.source, self.sink)
        boundary = [(u, v, d["capacity"]) for u, v, d in g.edges(data=True)
                    if u in left and v in right]
        assert value == cut_value == sum(n for _, _, n in boundary)
        return value, boundary

    def bounds(self):
        upper, upper_cut = self.maximum(self.destinations)
        other, other_cut = self.maximum(self.ends - self.destinations)
        return self.q - other, upper, other_cut, upper_cut

    def witness(self, k):
        """Construct complete trips with exactly k marked-origin/target-end pairs."""
        if not isinstance(k, int) or not 0 <= k <= self.q:
            return None
        g = self.network(self.ends)
        target, other = object(), object()
        for u in self.ends:
            capacity = g[u][self.sink]["capacity"]
            g.remove_edge(u, self.sink)
            g.add_edge(u, target if u in self.destinations else other, capacity=capacity)
        g.add_edge(target, self.sink, capacity=k)
        g.add_edge(other, self.sink, capacity=self.q-k)
        value, flow = nx.maximum_flow(g, self.source, self.sink)
        if value != self.q:
            return None
        marked = {}
        for u, v in self.counts:
            child = (target if u in self.destinations else other) if v == self.sink else v
            marked[u, v] = flow.get(u, {}).get(child, 0)
        rest = {e: n-marked[e] for e, n in self.counts.items()}
        paths = decompose(marked, self.source, self.sink) + decompose(rest, self.source, self.sink)
        check = Counter()
        for path, n in paths:
            for e in zip(path, path[1:]):
                check[e] += n
        assert check == Counter(self.counts)
        assert sum(n for p, n in paths if p[1] in self.origins and p[-2] in self.destinations) == k
        return paths


def enumerate_counts(counts, source, sink, starts, ends):
    """Independent tiny-instance oracle, enumerating paths with fixed edge totals."""
    if not any(counts.values()):
        return {0}
    u = next(v for (s, v), n in counts.items() if s == source and n)
    possible = set()
    def visit(path):
        if path[-1] == sink:
            delta = int(path[1] in starts and path[-2] in ends)
            rem = counts.copy()
            for e in zip(path, path[1:]):
                rem[e] -= 1
            possible.update(delta + val for val in enumerate_counts(rem, source, sink, starts, ends))
        else:
            for (a, b), n in counts.items():
                if a == path[-1] and n:
                    visit(path + [b])
    visit([source, u])
    return possible


def roadway(split):
    counts = {("start", "A"): 24, ("start", "B"): 16,
              ("east", "end"): 22, ("west", "end"): 18}
    if split:
        counts.update({("A","M"):17, ("A","N"):7, ("B","M"):9, ("B","N"):7,
                       ("M","east"):20, ("M","west"):6, ("N","east"):2, ("N","west"):12})
    else:
        counts.update({("A","M"):24, ("B","M"):16, ("M","east"):22, ("M","west"):18})
    return ODRange(counts, "start", "end", {"A"}, {"east"})


if __name__ == "__main__":
    for split, expected in [(False,(6,22)), (True,(11,19))]:
        problem = roadway(split)
        lo, hi, lower_cut, upper_cut = problem.bounds()
        assert (lo,hi) == expected
        for k in range(problem.q+1):
            assert (problem.witness(k) is not None) == (lo <= k <= hi)
        print(("two middle roads" if split else "one middle road"), (lo,hi),
              "complement cut", lower_cut, "target cut", upper_cut)
    rng = Random(220736)
    universe = list(product(("a","b"), ("c","d"), ("e","f")))
    for _ in range(150):
        counts = Counter()
        for _ in range(rng.randint(1,7)):
            path = ("s", *rng.choice(universe), "t")
            for e in zip(path, path[1:]):
                counts[e] += 1
        p = ODRange(counts, "s", "t", {"a"}, {"e"})
        lo,hi,_,_ = p.bounds()
        assert set(range(lo,hi+1)) == enumerate_counts(counts, "s","t",{"a"},{"e"})
        assert all(p.witness(k) is not None for k in range(lo, hi+1))
    print("150 exhaustive small-instance comparisons passed")

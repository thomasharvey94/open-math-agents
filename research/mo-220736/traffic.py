"""Exact, ranked explanations of complete road-edge occupancy snapshots.

Edges are distinct string identifiers. A route is (first time, tuple of edge IDs).
NetworkX supplies integer flow solvers. No vehicle IDs are introduced.
"""
from collections import Counter
from heapq import heappop, heappush
from itertools import count

import networkx as nx


class Traffic:
    def __init__(self, roads, snapshots, start=lambda t, a: 1,
                 stop=lambda t, a: 0, move=lambda t, a, b: 0):
        self.roads = dict(roads)
        self.snapshots = []
        self.start, self.stop, self.move = start, stop, move
        for snapshot in snapshots:
            row = {}
            for edge, n in sorted(snapshot.items()):
                if edge not in roads or type(n) is not int or n < 0:
                    raise ValueError((edge, n))
                if n:
                    row[edge] = n
            self.snapshots.append(row)
        # Group occupied successor edges by their tail vertex.
        self.arcs, self.blocks, self.caps, self.weights = [], [], [], []
        self.baseline = 0
        def cost(x):
            if type(x) is not int:
                raise ValueError("scale all prices to integers")
            return x
        for t, row in enumerate(self.snapshots):
            for a, n in row.items():
                self.baseline += n * (cost(start(t, a)) + cost(stop(t, a)))
        for t, (left, right) in enumerate(zip(self.snapshots, self.snapshots[1:])):
            outgoing = {}
            for b in right:
                outgoing.setdefault(roads[b][0], set()).add(b)
            first = len(self.arcs)
            for a in left:
                choices = outgoing.get(roads[a][1], set())
                for b in sorted(choices | ({a} if a in right else set())):
                    self.arcs.append((t, a, b))
                    self.caps.append(min(left[a], right[b]))
                    self.weights.append(cost(move(t, a, b)) - stop(t, a) - start(t+1, b))
            self.blocks.append(range(first, len(self.arcs)))

    def optimum(self, lower, upper, *, seed=None, boundary=None):
        """Cheapest aggregate plan in an integer box, or None if infeasible."""
        result = list(lower if seed is None else seed)
        times = range(len(self.blocks)) if boundary is None else (boundary,)
        for t in times:
            indices = self.blocks[t]
            left, right = dict(self.snapshots[t]), dict(self.snapshots[t+1])
            for i in indices:
                _, a, b = self.arcs[i]
                left[a] -= lower[i]
                right[b] -= lower[i]
            if min([0, *left.values(), *right.values()]) < 0:
                return None
            sink = ('sink',)
            graph = nx.DiGraph()
            graph.add_node(sink, demand=sum(left.values()))
            for a, n in left.items():
                graph.add_node(('L', a), demand=-n)
                graph.add_edge(('L', a), sink, capacity=n, weight=0)
            for b, n in right.items():
                graph.add_edge(('R', b), sink, capacity=n, weight=0)
            for i in indices:
                _, a, b = self.arcs[i]
                graph.add_edge(('L', a), ('R', b), capacity=upper[i]-lower[i],
                               weight=self.weights[i])
            _, flow = nx.network_simplex(graph)
            for i in indices:
                _, a, b = self.arcs[i]
                result[i] = lower[i] + flow['L', a]['R', b]
        return self.baseline + sum(x*w for x,w in zip(result,self.weights)), tuple(result)

    def ranked(self):
        """Generate every distinct transition matrix once in increasing score."""
        lo, hi = (0,) * len(self.arcs), tuple(self.caps)
        score, plan = self.optimum(lo, hi)
        serial = count()
        heap = [(score, next(serial), plan, lo, hi)]
        while heap:
            score, _, plan, lo, hi = heappop(heap)
            yield score, plan
            # First coordinate differing from the emitted optimum partitions the box.
            lower, upper = list(lo), list(hi)
            for i, x in enumerate(plan):
                for a, b in ((lower[i], x-1), (x+1, upper[i])):
                    if a > b:
                        continue
                    child_lo, child_hi = lower.copy(), upper.copy()
                    child_lo[i], child_hi[i] = a, b
                    # At other boundaries, all newly fixed coordinates equal the
                    # parent's optimizer, which therefore remains feasible and best.
                    best = self.optimum(child_lo, child_hi, seed=plan, boundary=self.arcs[i][0])
                    if best is not None:
                        price, candidate = best
                        heappush(heap, (price, next(serial), candidate,
                                        tuple(child_lo), tuple(child_hi)))
                lower[i] = upper[i] = x

    def matrices(self, plan):
        result = [{} for _ in self.blocks]
        for (t,a,b), x in zip(self.arcs, plan, strict=True):
            if x:
                result[t][a,b] = x
        return result

    def price_certificates(self, plan):
        """Construct row and column dual prices for an unconstrained optimum.

        Raises NetworkXUnbounded for a feasible suboptimal plan. The verifier only
        needs integer arithmetic to check the returned dual and the candidate.
        """
        result = []
        for t, indices in enumerate(self.blocks):
            left, right = self.snapshots[t:t+2]
            graph = nx.DiGraph()
            zero, seed = ('zero',), ('seed',)
            graph.add_node(zero)
            used_left, used_right = Counter(), Counter()
            for i in indices:
                _,a,b = self.arcs[i]
                gain = -self.weights[i]
                graph.add_edge(('L',a), ('R',b), weight=-gain)
                if plan[i]:
                    graph.add_edge(('R',b), ('L',a), weight=gain)
                    used_left[a] += plan[i]
                    used_right[b] += plan[i]
            for a,n in left.items():
                graph.add_edge(('L',a), zero, weight=0)
                if used_left[a] < n:
                    graph.add_edge(zero, ('L',a), weight=0)
            for b,n in right.items():
                graph.add_edge(zero, ('R',b), weight=0)
                if used_right[b] < n:
                    graph.add_edge(('R',b), zero, weight=0)
            for node in list(graph):
                graph.add_edge(seed,node,weight=0)
            distance = nx.single_source_bellman_ford_path_length(graph,seed)
            alpha = {a:distance['L',a]-distance[zero] for a in left}
            beta = {b:distance[zero]-distance['R',b] for b in right}
            result.append((alpha,beta))
        return result

    def trip_certificates(self):
        """Maximum continuation counts plus capacity-weighted vertex covers."""
        cert = []
        for t, indices in enumerate(self.blocks):
            left, right = self.snapshots[t:t+2]
            S, T = ('source',), ('sink',)
            graph = nx.DiGraph()
            graph.add_nodes_from([S,T])
            for a, n in left.items():
                graph.add_edge(S, ('L',a), capacity=n)
            for b, n in right.items():
                graph.add_edge(('R',b), T, capacity=n)
            infinity = sum(left.values())+1
            for i in indices:
                _, a, b = self.arcs[i]
                graph.add_edge(('L',a), ('R',b), capacity=infinity)
            value, flow = nx.maximum_flow(graph,S,T)
            _, (near, far) = nx.minimum_cut(graph,S,T)
            L = {a for a in left if ('L',a) in far}
            R = {b for b in right if ('R',b) in near}
            primal = {(a,b):flow['L',a]['R',b] for i in indices
                      for _,a,b in [self.arcs[i]] if flow['L',a]['R',b]}
            cert.append((value, primal, L, R))
        return cert


def leaves(initial, finished, children):
    """Lazy depth-first enumeration without a recursion bound on the input horizon."""
    stack = [iter((initial,))]
    while stack:
        try:
            state = next(stack[-1])
        except StopIteration:
            stack.pop()
            continue
        if finished(state):
            yield state
        else:
            stack.append(iter(children(state)))


def allocations(total, caps):
    """Bounded integer compositions with no infeasible prefixes."""
    suffix = [0] * (len(caps)+1)
    for j in reversed(range(len(caps))):
        suffix[j] = suffix[j+1] + caps[j]
    def children(state):
        j, left, row = state
        for n in range(max(0,left-suffix[j+1]),min(left,caps[j])+1):
            yield j+1,left-n,(*row,n)
    for _, left, row in leaves((0,total,()),lambda s:s[0] == len(caps),children):
        if left == 0:
            yield row


def routings(prefixes, outgoing):
    """Assign distinct prefix types to successor types or an end-of-trip slot."""
    groups = list(prefixes.items())
    cols = list(outgoing)
    def children(state):
        i, caps, assignments = state
        route, supply = groups[i]
        for row in allocations(supply,caps):
            used = [(route,b,n) for b,n in zip(cols,row) if n]
            yield i+1,[c-x for c,x in zip(caps,row)],assignments+used
    for _,caps,assigned in leaves((0,list(outgoing.values()),[]),lambda s:s[0] == len(groups),children):
        if not any(caps):
            yield assigned


def lifts(model, plan):
    """Yield all route multisets realizing this aggregate plan, without duplicates."""
    matrices = model.matrices(plan)
    edges = [list(row) for row in model.snapshots]
    outbound = [{a:{} for a in row} for row in edges]
    for t,matrix in enumerate(matrices):
        for (a,b), n in matrix.items():
            outbound[t][a][b] = n
    def children(state):
        t, i, incoming, next_prefixes, ended = state
        if i == len(edges[t]):
            yield t+1,0,next_prefixes,{},ended
            return
        a = edges[t][i]
        n = model.snapshots[t][a]
        prefix = Counter(incoming.get(a,{}))
        born = n - prefix.total()
        if born:
            prefix[(t,(a,))] = born
        dest = dict(outbound[t][a])
        died = n - sum(dest.values())
        if died:
            dest[None] = died
        for assignments in routings(prefix,dest):
            new = dict(next_prefixes)
            for b in outbound[t][a]:
                new[b] = new.get(b,Counter()).copy()
            done = ended.copy()
            for (s,p), b, mult in assignments:
                if b is None:
                    done[s,p] += mult
                else:
                    new[b][s,(*p,b)] += mult
            yield t,i+1,incoming,new,done
    horizon = len(edges)
    for state in leaves((0,0,{},{},Counter()),lambda s:s[0] == horizon,children):
        yield state[-1]


def explanations(model):
    for price, plan in model.ranked():
        for routes in lifts(model,plan):
            yield price, routes

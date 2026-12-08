"""Exact bounds on the cubic-ice configuration constant on the diamond lattice."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product

import numpy as np
import json


SHIFTS = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
ROOT = (0, 0, 0, 0)
LOWER = Fraction("1.5065673671")



def neighbors(vertex):
    x, y, z, parity = vertex
    direction = 1 - 2 * parity
    return tuple(
        (x + direction * dx, y + direction * dy, z + direction * dz, 1 - parity)
        for dx, dy, dz in SHIFTS
    )


class Graph:
    def __init__(self):
        self.vertex_bits = {}
        self.edge_bits = {}

    def vertex_bit(self, vertex):
        if vertex not in self.vertex_bits:
            self.vertex_bits[vertex] = 1 << len(self.vertex_bits)
        return self.vertex_bits[vertex]

    def edge_bit(self, vertex, neighbor):
        edge = (vertex, neighbor) if vertex[-1] == 0 else (neighbor, vertex)
        if edge not in self.edge_bits:
            self.edge_bits[edge] = 1 << len(self.edge_bits)
        return self.edge_bits[edge]

    @cache
    def steps(self, vertex):
        return tuple((neighbor, self.edge_bit(vertex, neighbor), self.vertex_bit(neighbor))
                     for neighbor in neighbors(vertex))

    def halves(self, start, blocked, radius):
        groups = defaultdict(list)

        def visit(vertex, edges, vertices, remaining):
            if remaining == 0:
                groups[vertex].append((edges, vertices))
                return
            for destination, edge, bit in self.steps(vertex):
                if not edge & (edges | blocked):
                    visit(destination, edges | edge, vertices | bit, remaining - 1)

        visit(start, 0, self.vertex_bit(start), radius)
        return groups


def edge_anchored_trails(half_limit):
    """Count circuits by length and number of distinct vertices through one edge."""
    graph = Graph()
    first, last = neighbors(ROOT)[:2]
    excluded = graph.edge_bit(ROOT, first) | graph.edge_bit(ROOT, last)
    root_bit = graph.vertex_bit(ROOT)
    for radius in range(2, half_limit + 1):
        from_first = graph.halves(first, excluded, radius)
        from_last = graph.halves(last, excluded, radius)
        length = 2 * radius + 2
        counts = [0] * (length + 1)
        for mid in from_first.keys() & from_last.keys():
            second_halves = from_last[mid]
            for used_first, vertices_first in from_first[mid]:
                vertices_first |= root_bit
                for used_second, vertices_second in second_halves:
                    if not used_first & used_second:
                        counts[(vertices_first | vertices_second).bit_count()] += 1
        yield length, {vertices: 3 * count for vertices, count in enumerate(counts) if count}


def rooted_cycles(length_limit):
    """Count simple-cycle overlaps at one edge and contacts at one vertex."""
    graph = Graph()
    root_bit = graph.vertex_bit(ROOT)
    root_edges = tuple(edge for _, edge, _ in graph.steps(ROOT))
    cycles = defaultdict(list)

    def visit(vertex, edges, vertices, first, length):
        for destination, edge, bit in graph.steps(vertex):
            if destination == ROOT:
                if length >= 5 and edge > first:
                    cycles[first | edge, length + 1].append(edges | edge)
            elif length < length_limit - 1 and not vertices & bit:
                visit(destination, edges | edge, vertices | bit, first, length + 1)

    for vertex, edge, bit in graph.steps(ROOT):
        visit(vertex, edge, root_bit | bit, edge, 1)

    at_edge = defaultdict(list)
    for (pair, length), masks in cycles.items():
        if pair & root_edges[0]:
            at_edge[length].extend(masks)

    repeated = Counter()
    for left_length, lefts in at_edge.items():
        for right_length, rights in at_edge.items():
            histogram = [0] * (min(left_length, right_length) + 1)
            for left in lefts:
                for right in rights:
                    histogram[(left & right).bit_count()] += 1
            for common, count in enumerate(histogram):
                if common > 1 and count:
                    repeated[left_length, right_length, common] = count

    contact = Counter()
    all_root_edges = sum(root_edges)
    for (left_pair, left_length), lefts in cycles.items():
        right_pair = all_root_edges ^ left_pair
        if left_pair < right_pair:
            for right_length in range(6, length_limit + 1, 2):
                rights = cycles.get((right_pair, right_length), ())
                contact[left_length + right_length] += sum(
                    not left & right for left in lefts for right in rights
                )

    return repeated, contact


def decay_lower(value, *, average=False):
    result = term = Fraction(1)
    for order in range(1, 8):
        term *= -value / order
        result += term / (order + 1) if average else term
    return max(Fraction(), result)


def estimate(trails, repeated, contact):
    single_mass = {
        length: sum(Fraction(2 * count, length * 3**vertices)
                    for vertices, count in by_vertices.items())
        for length, by_vertices in trails.items()
    }
    single_edge_mass = sum(length * mass / 2 for length, mass in single_mass.items())
    overlap = Counter()
    for (left, right, common), count in repeated.items():
        overlap[left] += Fraction(2 * count * (common - 1), common * 3**(left + right))

    singles = sum(
        mass * decay_lower(length * single_edge_mass - overlap[length] / mass, average=True)
        for length, mass in single_mass.items()
    )
    paired_mass = {
        length: Fraction(2 * count, 3**length) for length, count in contact.items() if count
    }
    paired_edge_mass = sum(length * mass / 2 for length, mass in paired_mass.items())
    pairs = sum(
        mass * decay_lower(length * single_edge_mass)
        * decay_lower(length * paired_edge_mass, average=True)
        for length, mass in paired_mass.items()
    )
    return singles + pairs


def certified_lower():
    trails = dict(edge_anchored_trails(12))
    repeated, contact = rooted_cycles(14)
    pressure = estimate(trails, repeated, contact)
    if pressure <= 0:
        raise ArithmeticError("nonpositive pressure bound")

    term = series = Fraction(1)
    for order in range(1, 6):
        term *= pressure / order
        series += term
    if Fraction(3, 2) * series < LOWER:
        raise ArithmeticError("computed lower bound is below the claim")
    return LOWER


# The 19-cell transfer and controls below are adapted from barton87, PR #228267.
# We refine the positive witness to bound the opposite endpoint of the same interval.
SIZE = 19
SHEAR = 8
# The order and sliced edges affect memory only. Edges are generated by the
# three in-layer offsets in incident_edges, in order by their B end.
ORDER = (19, 12, 30, 31, 4, 23, 5, 22, 24, 1, 20, 13, 32, 6, 25, 27, 7,
         26, 8, 33, 15, 34, 14, 21, 2, 28, 9, 16, 35, 3, 29, 10, 17, 36,
         0, 11, 37, 18)
CUTS = (0, 9, 14, 17, 33)
MAX_INT = (1 << 63) - 1
SCALE = 10**9
ITERATIONS = 7
DENOMINATOR = 10**10
ICE = tuple(bits for bits in product((0, 1), repeat=4) if sum(bits[:3]) == 1 + bits[3])
PUBLISHED = Fraction("1.52769873835")
BEST_PENDING = Fraction("1.5124131908")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def incident_edges(size, shear):
    # Vertex indices are A[0:size], B[0:size]. Positive horizontal
    # bits point from B to A. The last index at each vertex is vertical.
    incident = [[] for _ in range(2 * size)]
    for b in range(size):
        for color, a in enumerate((b, (b + 1) % size, (b + 1 - shear) % size)):
            edge = 3 * b + color
            incident[a].append(edge)
            incident[size + b].append(edge)
    require(all(len(edges) == 3 for edges in incident), "invalid horizontal degree")
    return [edges + [3 * size + v] for v, edges in enumerate(incident)]


def compile_plans(size, shear, order, cuts, pair_complements):
    require(sorted(order) == list(range(2 * size)), "invalid vertex order")
    require(len(set(cuts)) == len(cuts) and all(0 <= e < 3 * size for e in cuts),
            "invalid sliced edges")
    incident = incident_edges(size, shear)
    output_labels = list(range(3 * size, 4 * size))
    input_labels = list(range(4 * size, 5 * size))
    assignments = product((0, 1), repeat=len(cuts))
    plans = []
    for assignment in assignments:
        if pair_complements and assignment[0] == 1:
            continue
        fixed = dict(zip(cuts, assignment))
        labels = input_labels.copy()
        plan = []
        for v in order:
            local = incident[v]
            writes = [e for e in local if e not in labels and e not in fixed]
            next_labels = [e for e in labels if e not in local] + writes
            pairs = []
            for pattern in ICE:
                bits = dict(zip(local, pattern))
                if any(bits[e] != fixed[e] for e in local if e in fixed):
                    continue
                read = tuple(bits[e] if e in local else slice(None) for e in labels)
                write = tuple(bits[e] if e in writes else slice(None) for e in next_labels)
                pairs.append((read, write))
            plan.append(((2,) * len(next_labels), pairs))
            labels = next_labels
        require(sorted(labels) == output_labels, "wrong final axes")
        plans.append((plan, tuple(labels.index(e) for e in output_labels)))
    return plans


def apply(vector, plans, pair_complements=False):
    require(vector.dtype == np.int64 and int(vector.min()) >= 0, "invalid input")
    flip = (slice(None, None, -1),) * vector.ndim
    if pair_complements:
        require(np.array_equal(vector, vector[flip]), "complement pairing needs a symmetric vector")
    total = np.zeros_like(vector)
    initial_max = int(vector.max())
    for plan, permutation in plans:
        array = vector
        bound = initial_max
        for shape, pairs in plan:
            multiplier = len(pairs)
            if bound * multiplier > MAX_INT:
                bound = int(array.max())
            bound *= multiplier
            require(bound <= MAX_INT, "vertex addition may overflow")
            next_array = np.zeros(shape, dtype=np.int64)
            for source, target in pairs:
                next_array[target] += array[source]
            array = next_array
        array = array.transpose(permutation)
        multiplicity = 2 if pair_complements else 1
        require(int(total.max()) + multiplicity * int(array.max()) <= MAX_INT,
                "slice sum may overflow")
        total += array
        if pair_complements:
            total += array[flip]
    return total


def trace_control():
    # With one cell per layer there are three parallel in-layer bonds.
    # The two gap states are disconnected by flux and each has exactly
    # three choices of in-layer orientation, so the transfer is 3 I.
    plans = compile_plans(1, 0, (1, 0), (), False)
    for state in (0, 1):
        basis = np.zeros(2, dtype=np.int64)
        basis[state] = 1
        require(np.array_equal(apply(basis, plans), 3 * basis), "single-cell control")

    # Also check slice pairing on a multivertex section with a nonconstant
    # complement-invariant vector.
    order = (3, 0, 4, 1, 5, 2)
    vector = np.array([1, 2, 5, 8, 8, 5, 2, 1], dtype=np.int64).reshape((2,) * 3)
    whole = compile_plans(3, 2, order, (), False)
    split = compile_plans(3, 2, order, (0, 1), True)
    require(np.array_equal(apply(vector, whole), apply(vector, split, True)),
            "complement-paired slicing control")


def certified_upper():
    trace_control()
    plans = compile_plans(SIZE, SHEAR, ORDER, CUTS, True)
    max_rank = max(len(shape) for plan, _ in plans for shape, _ in plan)
    require(max_rank == 24, "unexpected tensor width")
    shape = (2,) * SIZE
    vector = np.full(shape, SCALE, dtype=np.int64)
    flux = np.array([i.bit_count() for i in range(1 << SIZE)], dtype=np.uint8).reshape(shape)
    masks = [flux == k for k in range(SIZE + 1)]
    for step in range(ITERATIONS + 1):
        image = apply(vector, plans, True)
        if step == 0:
            require(int(image.max()) == 10090197 * SCALE, "19-cell row-sum control")
        if step == ITERATIONS:
            break
        for mask in masks:
            values = image[mask]
            largest = int(values.max())
            divisor = max(1, (largest + SCALE - 1) // SCALE)
            require(largest + divisor - 1 <= MAX_INT, "normalization may overflow")
            vector[mask] = np.maximum(1, (values + divisor - 1) // divisor)
    require(int(vector.min()) > 0, "comparison vector must be positive")
    ratio = max(Fraction(y, x) for x, y in zip(vector.ravel().tolist(), image.ravel().tolist()))
    require(ratio < BEST_PENDING**(2 * SIZE), "ratio misses the tighter prior claim")
    lo, hi = 3 * DENOMINATOR // 2, 2 * DENOMINATOR
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fraction(mid, DENOMINATOR)**(2 * SIZE) >= ratio:
            hi = mid
        else:
            lo = mid
    upper = Fraction(hi, DENOMINATOR)
    require(ratio <= upper**(2 * SIZE) and upper < BEST_PENDING < PUBLISHED, "root check failed")
    print(f"{1 << SIZE} states checked, {len(plans)} paired slices, maximum tensor rank {max_rank}")
    print(f"max (M^t v)/v = {ratio}")
    return upper


if __name__ == "__main__":
    print(json.dumps({"interval": [str(certified_lower()), str(certified_upper())]}))

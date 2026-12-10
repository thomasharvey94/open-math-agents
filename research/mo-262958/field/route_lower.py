"""Capacity-aware cut-packing lower bounds for closed truck rebalancing."""

from functools import lru_cache
from math import isfinite, isqrt
from operator import index


WEIGHT_SCALE = 1_000_000
PROJECTIONS = (
    (1, 0), (4, 1), (2, 1), (1, 1), (1, 2), (1, 4),
    (0, 1), (-1, 4), (-1, 2), (-1, 1), (-2, 1), (-4, 1),
)


def _checked_problem(net, depot, capacity, cost):
    net = tuple(map(index, net))
    depot, capacity = index(depot), index(capacity)
    n = len(net)
    if not 0 <= depot < n or capacity <= 0:
        raise ValueError("an existing depot and a positive integer capacity are required")
    cost = tuple(tuple(map(index, row)) for row in cost)
    if len(cost) != n or any(len(row) != n for row in cost):
        raise ValueError("cost must be a square matrix aligned with net")
    if any(cost[i][j] < 0 or cost[i][j] != cost[j][i]
           for i in range(n) for j in range(i, n)):
        raise ValueError("costs must be nonnegative and symmetric")
    return net, depot, capacity, cost


def _indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def _requirement(net, capacity, stations):
    if not any(net[i] for i in stations):
        return 0
    return max(1, (abs(sum(net[i] for i in stations)) + capacity - 1) // capacity)


def _squared_dist(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def _candidate_masks(xy, depot, cost):
    """Return bit masks, always choosing the side without the depot."""
    n = len(xy)
    full = (1 << n) - 1
    depot_bit = 1 << depot
    masks = set()

    def add(mask):
        if mask & depot_bit:
            mask ^= full
        if mask:
            masks.add(mask)

    for i in range(n):
        add(1 << i)

    def prefixes(keys, wanted):
        order = sorted(range(n), key=lambda i: (keys[i], i))
        mask = 0
        for pos, i in enumerate(order, 1):
            mask |= 1 << i
            if (pos == n or keys[i] != keys[order[pos]]) and pos in wanted:
                add(mask)

    all_sizes = range(1, n, max(1, n // 110))
    for dx, dy in PROJECTIONS:
        prefixes([dx * x + dy * y for x, y in xy], all_sizes)

    # Use a small number of dispersed centres, plus local pairs at every
    # vertex. Squared integer distances make tie handling reproducible.
    nearest = [_squared_dist(p, xy[depot]) for p in xy]
    landmarks = {depot}
    for _ in range(min(n, 2 * isqrt(n) + 1) - 1):
        c = max((i for i in range(n) if i not in landmarks),
                key=lambda i: (nearest[i], -i))
        landmarks.add(c)
        nearest = [min(d, _squared_dist(xy[c], p)) for d, p in zip(nearest, xy)]
    for i in range(n):
        sizes = (2, 4, 6)
        if i in landmarks:
            sizes = (*sizes, 8, 12, 17, 24, 34, n // 2, 2 * n // 3)
        prefixes([_squared_dist(xy[i], p) for p in xy], sizes)

    # Observe contiguous cost-based clusters during Kruskal's algorithm.
    # These cuts remain useful when the costs depart from the projection.
    labels = list(range(n))
    clusters = [1 << i for i in range(n)]

    def find(i):
        while i != labels[i]:
            labels[i] = labels[labels[i]]
            i = labels[i]
        return i

    edge_order = sorted((cost[i][j], i, j) for i in range(n) for j in range(i + 1, n))
    zero_components = None
    for distance, i, j in edge_order:
        if distance and zero_components is None:
            zero_components = tuple(c for c in clusters if c.bit_count() > 1)
        a, b = find(i), find(j)
        if a == b:
            continue
        if clusters[a].bit_count() < clusters[b].bit_count():
            a, b = b, a
        labels[b] = a
        clusters[a] |= clusters[b]
        clusters[b] = 0
        add(clusters[a])
    if zero_components is None:
        zero_components = tuple(c for c in clusters if c.bit_count() > 1)

    # A cut splitting a zero-cost component is forced to have zero weight.
    return tuple(sorted(mask for mask in masks if all(
        (mask & group) in (0, group) for group in zero_components
    )))


@lru_cache(maxsize=5)
def _geometry(xy, depot, cost):
    import numpy as np

    masks = _candidate_masks(xy, depot, cost)
    n = len(xy)
    left, right = np.triu_indices(n, k=1)
    membership = np.zeros((n, len(masks)), dtype=bool)
    for cut, mask in enumerate(masks):
        membership[list(_indices(mask)), cut] = True

    # The depot star bounds every variable even if the costs do not form
    # a metric. Local arcs improve the first relaxation before separation.
    seeded = {tuple(sorted((i, depot))) for i in range(n) if i != depot}
    for i in range(n):
        closest = sorted((j for j in range(n) if j != i),
                         key=lambda j: (cost[i][j], j))[:5]
        seeded.update(tuple(sorted((i, j))) for j in closest)
    base_rows = tuple(j for j, pair in enumerate(zip(left, right)) if pair in seeded)
    return masks, left, right, membership, base_rows


def _crossings(membership, left, right, rows, columns):
    a = membership[left[rows, None], columns[None, :]]
    b = membership[right[rows, None], columns[None, :]]
    return a != b


def _round_down(value):
    if value <= 0 or not isfinite(value):
        return 0
    num, den = float(value).as_integer_ratio()
    return num * WEIGHT_SCALE // den


def _lp_weights(net, depot, capacity, cost, geom):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    from threadpoolctl import threadpool_limits

    masks, left, right, membership, base_rows = geom
    requirements = [_requirement(net, capacity, tuple(_indices(mask))) for mask in masks]
    columns = np.flatnonzero(requirements)
    if not len(columns):
        return (), 0, 0
    # The application uses whole metres. For extreme Python integer costs,
    # fall back to the exact one-cut comparison instead of rounding inputs
    # before the LP.
    max_cost = max(max(row) for row in cost)
    if max_cost > 2**45 or max(requirements) > 2**45:
        return _best_single_cut(net, capacity, cost, masks), 0, 0
    prices = np.fromiter((cost[i][j] for i, j in zip(left, right)), float)
    objective = -2 * np.asarray(requirements, dtype=float)[columns]
    n = len(net)
    rows = np.asarray(base_rows, dtype=np.intp)
    included = np.zeros(len(left), dtype=bool)
    included[rows] = True
    last = None
    rounds = 0
    used_rows = len(rows)
    with threadpool_limits(limits=1, user_api="blas"):
        for _ in range(5):
            a = csr_matrix(_crossings(membership, left, right, rows, columns), dtype=float)
            res = linprog(objective, A_ub=a, b_ub=prices[rows], bounds=(0, None),
                          method="highs-ds")
            if not res.success or not np.isfinite(res.x).all():
                break
            rounds += 1
            used_rows = len(rows)
            last = res.x
            support = np.flatnonzero(last > 0)
            excess = -prices.copy()
            for start in range(0, len(left), 1024):
                stop = min(len(left), start + 1024)
                step = np.arange(start, stop)
                contrib = _crossings(membership, left, right, step, columns[support])
                excess[step] += contrib @ last[support]
            violated = np.flatnonzero((excess > 1e-7) & ~included)
            if not len(violated):
                break
            # All violations are handled by exact scaling at the end. Adding
            # the largest ones first limits the optimization problem's size.
            batch = min(len(violated), max(2 * n, 50))
            relative = excess[violated] / np.maximum(prices[violated], 1)
            added = violated[np.argpartition(relative, -batch)[-batch:]]
            rows = np.sort(np.concatenate((rows, added)))
            included[added] = True
    if last is None:
        return _best_single_cut(net, capacity, cost, masks), rounds, used_rows
    return tuple((masks[c], w) for c, val in zip(columns, last)
                 if (w := _round_down(val)) > 0), rounds, used_rows


def _best_single_cut(net, capacity, cost, masks):
    best = (0, 0, 0)
    full = (1 << len(net)) - 1
    for mask in masks:
        inside = tuple(_indices(mask))
        req = _requirement(net, capacity, inside)
        if req:
            outside = tuple(_indices(full ^ mask))
            price = min(cost[i][j] for i in inside for j in outside)
            best = max(best, (2 * req * price, mask, price))
    return ((best[1], best[2] * WEIGHT_SCALE),) if best[0] else ()


def _arc_loads(n, weights):
    full = (1 << n) - 1
    load = [0] * (n * n)
    for mask, weight in weights:
        inside = tuple(_indices(mask))
        outside = tuple(_indices(full ^ mask))
        for i in inside:
            for j in outside:
                # Store the undirected constraint at its upper-triangle index.
                key = i * n + j if i < j else j * n + i
                load[key] += weight
    return load


def _repair(weights, cost, net, capacity):
    """Enforce the exact arc constraints by decreasing only weights."""
    n = len(cost)
    loads = _arc_loads(n, weights)
    num = den = 1
    violations = []
    for i in range(n):
        for j in range(i + 1, n):
            use = loads[i * n + j]
            limit = WEIGHT_SCALE * cost[i][j]
            if use > limit:
                violations.append((use - limit, i, j))
                if limit * den < use * num:
                    num, den = limit, use
    if not violations:
        return weights

    # Uniform scaling is one exact repair. Selective removal can preserve
    # more of the objective when the LP stops before all arcs are present.
    scaled = tuple(weight * num // den for _, weight in weights)
    remaining = [weight for _, weight in weights]
    requirements = [_requirement(net, capacity, tuple(_indices(mask))) for mask, _ in weights]
    violations.sort(reverse=True)
    affected_arcs = [[] for _ in weights]
    cuts_by_arc = []
    deficits = []
    for arc, (excess, i, j) in enumerate(violations):
        bits = (1 << i) | (1 << j)
        crossing = [k for k, (mask, _) in enumerate(weights) if (mask & bits) not in (0, bits)]
        cuts_by_arc.append(crossing)
        deficits.append(excess)
        for k in crossing:
            affected_arcs[k].append(arc)
    for arc, crossing in enumerate(cuts_by_arc):
        for k in sorted(crossing, key=lambda k: (requirements[k], -len(affected_arcs[k]), k)):
            if deficits[arc] <= 0:
                break
            decrease = min(deficits[arc], remaining[k])
            remaining[k] -= decrease
            for w in affected_arcs[k]:
                deficits[w] -= decrease
        if deficits[arc] > 0:
            raise ArithmeticError("exact cut repair did not remove an arc overload")
    repaired = max((scaled, remaining), key=lambda values: sum(
        q * value for q, value in zip(requirements, values)
    ))
    return tuple((mask, weight) for (mask, _), weight in zip(weights, repaired) if weight)


def verify_certificate(net, depot, capacity, cost, certificate):
    """Check the serialized witness using Python integer arithmetic only."""
    net, depot, capacity, cost = _checked_problem(net, depot, capacity, cost)
    n = len(net)
    scale = index(certificate["scale"])
    if scale <= 0:
        raise ValueError("nonpositive certificate scale")
    weights = []
    numerator = 0
    for cut in certificate["cuts"]:
        stations = tuple(map(index, cut["stations"]))
        if (not stations or len(set(stations)) != len(stations)
                or any(i == depot or not 0 <= i < n for i in stations)):
            raise ValueError("invalid serviced cut")
        weight = index(cut["weight_units"])
        req = _requirement(net, capacity, stations)
        if weight <= 0 or req <= 0 or index(cut["crossings_each_way"]) != req:
            raise ValueError("invalid weight, or the cut crossing bound disagrees")
        weights.append((sum(1 << i for i in stations), weight))
        numerator += 2 * req * weight
    load = _arc_loads(n, weights)
    for i in range(n):
        for j in range(i + 1, n):
            if load[i * n + j] > cost[i][j] * scale:
                raise ValueError(f"cut weights exceed cost of arc {(i, j)}")
    bound = (numerator + scale - 1) // scale
    if certificate["checked_arcs"] != n * (n - 1) // 2:
        raise ValueError("certificate checked-arc count disagrees with the input")
    if numerator != certificate["objective_numerator"] or bound != certificate["lower_bound_m"]:
        raise ValueError("certificate objective disagrees with verified cut sum")
    return bound


def lower_bounds(xy, net, depot, capacity, cost):
    """Return (metres, JSON-compatible witness) for any feasible serviced tour.

    Each cut excludes the depot. Its net load change implies at least
    ceil(abs(net)/capacity) crossings in one direction. A closed walk
    crosses equally often in both directions and reaches every required
    station, so each selected cut contributes at least twice the larger
    of one and the capacity ceiling. This does not require a metric or
    restrict the number of visits to a station.
    """
    net, depot, capacity, cost = _checked_problem(net, depot, capacity, cost)
    xy = tuple(tuple(map(index, point)) for point in xy)
    n = len(net)
    if len(xy) != n or any(len(point) != 2 for point in xy):
        raise ValueError("one integer coordinate pair per net entry is required")
    if any(net[i] for i in range(n) if i != depot):
        geometry = _geometry(xy, depot, cost)
        weights, rounds, rows = _lp_weights(net, depot, capacity, cost, geometry)
        weights = _repair(weights, cost, net, capacity)
    else:
        weights, rounds, rows = (), 0, 0
    cuts = []
    objective = 0
    for mask, weight in weights:
        stations = list(_indices(mask))
        req = _requirement(net, capacity, stations)
        cuts.append({"stations": stations, "weight_units": weight, "crossings_each_way": req})
        objective += 2 * req * weight
    bound = (objective + WEIGHT_SCALE - 1) // WEIGHT_SCALE
    cert = {
        "scale": WEIGHT_SCALE,
        "cuts": cuts,
        "objective_numerator": objective,
        "lower_bound_m": bound,
        "checked_arcs": n * (n - 1) // 2,
        "lp_rounds": rounds,
        "lp_arcs": rows,
    }
    verify_certificate(net, depot, capacity, cost, cert)
    return bound, cert

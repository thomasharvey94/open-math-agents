"""Exact dual certificates coupling vehicle, load, stop and cut flows."""

from fractions import Fraction
from math import isfinite
from operator import index


SCALE = 1_000_000


def _inputs(net, depot, capacity, cost):
    net = tuple(map(index, net))
    depot, capacity = index(depot), index(capacity)
    n = len(net)
    if not 0 <= depot < n or capacity <= 0:
        raise ValueError("an existing depot and positive capacity are required")
    if sum(net):
        raise ValueError("net must sum to zero for a truck that starts and ends empty")
    cost = tuple(tuple(map(index, row)) for row in cost)
    if len(cost) != n or any(len(row) != n or min(row) < 0 for row in cost):
        raise ValueError("cost must be a nonnegative square matrix aligned with net")
    visits = [(abs(v) + capacity - 1) // capacity for v in net]
    if any(net[i] for i in range(n) if i != depot):
        visits[depot] = max(1, visits[depot])
    return net, depot, capacity, cost, visits


def _cut(net, depot, capacity, stations):
    stations = tuple(sorted(map(index, stations)))
    if (not stations or len(set(stations)) != len(stations)
            or any(i == depot or not 0 <= i < len(net) for i in stations)
            or not any(net[i] for i in stations)):
        raise ValueError("invalid serviced cut")
    k = max(1, (abs(sum(net[i] for i in stations)) + capacity - 1) // capacity)
    return stations, k


def _exit_loads(n, cuts, prices):
    exit_load = [[0] * n for _ in range(n)]
    all_nodes = set(range(n))
    for (inside, _), price in zip(cuts, prices):
        if price:
            outside = all_nodes.difference(inside)
            for i in inside:
                for j in outside:
                    exit_load[i][j] += price
    return exit_load


def _rhs_without_vehicle(cost, q, scale, W, z, cuts, y):
    n = len(cost)
    loads = _exit_loads(n, cuts, y)
    return [[scale * cost[i][j] - z[i] - loads[i][j] - q * max(0, W[i] - W[j])
             for j in range(n)] for i in range(n)]


def _vehicle_repair(V, rhs, depot):
    """Solve V_i <= V_j + rhs_ij with exact difference constraints."""
    V = list(V)
    n = len(V)
    for _ in range(n):
        changed = False
        for i in range(n):
            for j in range(n):
                if i != j and V[i] > V[j] + rhs[i][j]:
                    V[i] = V[j] + rhs[i][j]
                    changed = True
        if not changed:
            gauge = V[depot]
            return tuple(v - gauge for v in V)
    return None


def _score(net, visits, cuts, W, z, y):
    return sum(a * b for a, b in zip(net, W)) + sum(a * b for a, b in zip(visits, z)) + sum(
        k * price for (_, k), price in zip(cuts, y)
    )


def _decode(net, depot, capacity, certificate):
    scale = index(certificate["scale"])
    V = tuple(map(index, certificate["vehicle_potential_units"]))
    W = tuple(map(index, certificate["load_potential_units"]))
    z = tuple(map(index, certificate["visit_price_units"]))
    if scale <= 0 or not len(V) == len(W) == len(z) == len(net) or min(z) < 0:
        raise ValueError("invalid dual scale or vertex coefficients")
    cuts = []
    y = []
    for entry in certificate["cuts"]:
        sides, req = _cut(net, depot, capacity, entry["stations"])
        price = index(entry["escape_price_units"])
        if price <= 0 or req != index(entry["crossings_each_way"]):
            raise ValueError("invalid dual cut coefficient")
        cuts.append((sides, req))
        y.append(price)
    return scale, V, W, z, cuts, y


def verify_dual(net, depot, capacity, cost, certificate):
    """Recompute all directed arc inequalities, then return the integer bound."""
    net, depot, capacity, cost, visits = _inputs(net, depot, capacity, cost)
    n = len(net)
    scale, V, W, z, cuts, y = _decode(net, depot, capacity, certificate)
    rhs = _rhs_without_vehicle(cost, capacity, scale, W, z, cuts, y)
    for i in range(n):
        for j in range(n):
            if i != j and V[i] - V[j] > rhs[i][j]:
                raise ValueError(f"dual inequality fails on arc {(i, j)}")
    objective = _score(net, visits, cuts, W, z, y)
    bound = (objective + scale - 1) // scale
    if (certificate["objective_numerator"] != objective or certificate["lower_bound_m"] != bound
            or certificate["checked_directed_arcs"] != n * (n - 1)):
        raise ValueError("reported objective or arc count disagrees with the certificate")
    return bound


def _fallback(cost, cuts, weight_units, scale):
    """Lift undirected cut prices and use any remaining outgoing slack."""
    n = len(cost)
    exits = _exit_loads(n, cuts, weight_units)
    factor = Fraction(1)
    for i in range(n):
        for j in range(i + 1, n):
            paid = exits[i][j] + exits[j][i]
            if paid:
                factor = min(factor, Fraction(scale * min(cost[i][j], cost[j][i]), paid))
    weights = tuple((w * factor.numerator) // factor.denominator for w in weight_units)
    V = [0] * n
    for (stations, _), w in zip(cuts, weights):
        for i in stations:
            V[i] -= w
    W = (0,) * n
    y = tuple(2 * w for w in weights)
    rhs = _rhs_without_vehicle(cost, 0, scale, W, (0,) * n, cuts, y)
    z = tuple(min((rhs[i][j] - V[i] + V[j] for j in range(n) if i != j), default=0)
              for i in range(n))
    return scale, tuple(V), W, z, y


def _solve_float(net, depot, capacity, cost, visits, cuts):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack
    from threadpoolctl import threadpool_limits

    n = len(net)
    nodes = np.arange(n, dtype=np.intp)
    xs, ys = np.nonzero(~np.eye(n, dtype=bool))
    prices = np.fromiter((cost[i][j] for i, j in zip(xs, ys)), dtype=float)
    objective = -np.asarray((0,) * n + net + tuple(visits) + tuple(k for _, k in cuts), float)
    bounds = [(None, None)] * (2 * n)
    bounds[depot] = bounds[n + depot] = (0, 0)
    bounds += [(0, None) if req else (0, 0) for req in visits] + [(0, None)] * len(cuts)
    membership = np.zeros((n, len(cuts)), dtype=bool)
    for k, (stations, _) in enumerate(cuts):
        membership[list(stations), k] = True

    chosen = {i * n + depot for i in range(n) if i != depot}
    chosen.update(depot * n + i for i in range(n) if i != depot)
    for i in range(n):
        closest = sorted((j for j in range(n) if j != i),
                         key=lambda j: (min(cost[i][j], cost[j][i]), j))[:5]
        chosen.update(i * n + j for j in closest)
        chosen.update(j * n + i for j in closest)
    included = np.fromiter(
        (i * n + j in chosen or not cost[i][j] for i, j in zip(xs, ys)), dtype=bool
    )
    result = None
    rounds = 0
    rows_used = 0
    with threadpool_limits(limits=1, user_api="blas"):
        for _ in range(7):
            ids = np.flatnonzero(included)
            i, j = xs[ids], ys[ids]
            row = np.arange(len(ids))
            a = coo_matrix((np.concatenate((np.ones(len(ids)), -np.ones(len(ids)))),
                            (np.tile(row, 2), np.concatenate((i, j)))), shape=(len(ids), n)).tocsr()
            stops = csr_matrix((np.ones(len(ids)), (row, i)), shape=(len(ids), n))
            escape = csr_matrix(membership[i] & ~membership[j], dtype=float)
            load0 = hstack((a, csr_matrix(a.shape), stops, escape), format="csr")
            loadq = hstack((a, capacity * a, stops, escape), format="csr")
            model = vstack((load0, loadq), format="csr")
            res = linprog(objective, A_ub=model, b_ub=np.tile(prices[ids], 2),
                          bounds=bounds, method="highs-ds")
            if not res.success or not np.isfinite(res.x).all():
                break
            result = res.x
            rounds += 1
            rows_used = len(ids)
            V, W, z, y = (result[:n], result[n:2*n], result[2*n:3*n], result[3*n:])
            delta = V[xs] - V[ys] + z[xs] + capacity * np.maximum(0, W[xs] - W[ys]) - prices
            support = np.flatnonzero(y > 0)
            for start in range(0, len(xs), 1024):
                rows = slice(start, start + 1024)
                outgoing = membership[xs[rows, None], support]
                incoming = membership[ys[rows, None], support]
                delta[rows] += (outgoing & ~incoming) @ y[support]
            violated = np.flatnonzero((delta > 1e-7) & ~included)
            if not len(violated):
                break
            scores = delta[violated] / np.maximum(1, prices[violated])
            batch = min(len(violated), max(2 * n, 80))
            added = violated[np.argpartition(scores, -batch)[-batch:]]
            included[added] = True
    return result, rounds, rows_used


def _floor(value):
    x, y = float(value).as_integer_ratio()
    return x * SCALE // y


def _rationalize(solution, depot, capacity, cost, cuts):
    n = len(cost)
    if solution is None:
        return None
    if any(not isfinite(float(v)) for v in solution):
        return None
    V = tuple(_floor(v) for v in solution[:n])
    W = tuple(_floor(w) for w in solution[n:2*n])
    z = tuple(_floor(max(0., v)) for v in solution[2*n:3*n])
    y = tuple(_floor(max(0., v)) for v in solution[3*n:])
    rhs = _rhs_without_vehicle(cost, capacity, SCALE, W, z, cuts, y)
    potential = _vehicle_repair(V, rhs, depot)
    if potential is not None:
        return SCALE, potential, W, z, y

    # If the approximate solution violates the omitted rows, scale the
    # load and cut prices before reconstructing the vehicle potential.
    # Positive costs admit a direct common scale from the full arc scan.
    factor = Fraction(1)
    for i in range(n):
        for j in range(n):
            if i == j or not cost[i][j]:
                continue
            limit = SCALE * cost[i][j]
            use = limit + V[i] - V[j] - rhs[i][j]
            if use > limit:
                factor = min(factor, Fraction(limit, use))
    for reserve in (Fraction(999999, 1000000), Fraction(9999, 10000),
                    Fraction(999, 1000), Fraction(99, 100), Fraction(9, 10)):
        shrink = factor * reserve
        A, B, C, D = [tuple(v * shrink.numerator // shrink.denominator for v in vector)
                      for vector in (V, W, z, y)]
        rhs = _rhs_without_vehicle(cost, capacity, SCALE, B, C, cuts, D)
        potential = _vehicle_repair(A, rhs, depot)
        if potential is not None:
            return SCALE, potential, B, C, D
    return None


def dual_lower_bounds(net, depot, capacity, cost, cut_certificate=None):
    """Return a certified integer lower bound and JSON-compatible witness.

    Costs may be directed. The certificate charges each arc for a
    vehicle potential difference, its origin visit price, escape-cut
    prices, and a load potential difference times the carried load.
    Testing the load endpoints 0 and capacity suffices for every load.
    """
    net, depot, capacity, cost, visits = _inputs(net, depot, capacity, cost)
    n = len(net)
    scale = 1 if cut_certificate is None else index(cut_certificate["scale"])
    if scale <= 0:
        raise ValueError("invalid input cut scale")
    weights = {}
    if cut_certificate is not None:
        for c in cut_certificate["cuts"]:
            value = index(c["weight_units"])
            if value <= 0:
                continue
            stations, req = _cut(net, depot, capacity, c["stations"])
            weights[stations, req] = value + weights.get((stations, req), 0)
    cuts = tuple(sorted(weights))
    fallback = _fallback(cost, cuts, tuple(weights[c] for c in cuts), scale)
    rounds, rows = 0, 0
    candidate = None
    if n > 1 and any(visits) and max(capacity, max(map(max, cost)), max(map(abs, net))) <= 2**40:
        solution, rounds, rows = _solve_float(net, depot, capacity, cost, visits, cuts)
        candidate = _rationalize(solution, depot, capacity, cost, cuts)

    chosen = max((fallback, candidate) if candidate else (fallback,),
                 key=lambda d: Fraction(_score(net, visits, cuts, *d[2:]), d[0]))
    scale, V, W, z, y = chosen
    objective = _score(net, visits, cuts, W, z, y)
    bound = (objective + scale - 1) // scale
    certificate = {
        "scale": scale,
        "vehicle_potential_units": list(V),
        "load_potential_units": list(W),
        "visit_price_units": list(z),
        "cuts": [{"stations": list(s), "crossings_each_way": k, "escape_price_units": p}
                 for (s, k), p in zip(cuts, y) if p],
        "objective_numerator": objective,
        "lower_bound_m": bound,
        "checked_directed_arcs": n * (n - 1),
        "lp_rounds": rounds,
        "lp_arcs": rows,
    }
    verify_dual(net, depot, capacity, cost, certificate)
    return bound, certificate

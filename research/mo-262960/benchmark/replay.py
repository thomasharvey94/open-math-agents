"""Certified clock replay for public-domain annual Nile data and a synthetic fBm check."""

from bisect import bisect_right
import csv
from fractions import Fraction as Q
from math import floor, sqrt
from pathlib import Path
from random import Random
from statistics import mean


def path_value(path, t):
    i = min(floor(t), len(path) - 2)
    return path[i] + (t - i) * (path[i + 1] - path[i])


def range_on(path, left, right):
    values = [path_value(path, left), path_value(path, right)]
    values.extend(path[j] for j in range(floor(left) + 1, floor(right) + 1))
    return min(values), max(values)


def excursion(values, threshold):
    return any(x < threshold and y < threshold for x, y in zip(values, values[1:]))


def exp_neg_upper(x, degree=32):
    term = total = Q(1)
    for k in range(1, degree + 1):
        term *= x / k
        total += term
    return 1 / total


def clock_failure(periods, rate, tolerance):
    offset = rate * tolerance
    return min(Q(1), 2 * sum(
        exp_neg_upper(offset * offset / (2 * (rate * year + offset)))
        for year in range(1, periods + 1)
    ))


def outward_decimal(x, digits, upper=False):
    scale = 10**digits
    directed = -floor(-scale*x) if upper else floor(scale*x)
    return f"{directed // scale}.{directed % scale:0{digits}d}"


def replay(paths, slices, phases, step, limit, tolerance, threshold):
    """Count exact template witnesses and enclose the perturbed Markov readout."""
    periods = len(paths[0]) - 1
    delta = Q(1, slices)
    if any(len(path) != periods + 1 or max(map(abs, path)) > step * limit for path in paths):
        raise ValueError("all paths must fit the same time and amplitude grids")
    intervals = [
        (max(0, year - tolerance - delta), min(periods, year + tolerance))
        for year in range(periods + 1)
    ]
    intervals[0] = (Q(0), Q(0))

    exact = certain = possible = 0
    for path in paths:
        bounds = [range_on(path, left, right) for left, right in intervals]
        # Quantization by floor is monotone, so apply it to both endpoints.
        lower = [step * floor(a / step) for a, _ in bounds]
        upper = [step * floor(b / step) + step / 2 for _, b in bounds]
        exact += excursion(path, threshold)
        certain += excursion(upper, threshold)
        possible += excursion(lower, threshold)

    failure = clock_failure(periods, slices * phases, tolerance)
    # Template and clock are independent.
    lo = Q(certain, len(paths)) * (1 - failure)
    hi = Q(possible, len(paths)) + (1 - Q(possible, len(paths))) * failure
    return (exact, certain, possible), (lo, hi), failure


def cholesky_factor(hurst, n):
    times = [i / n for i in range(1, n + 1)]
    lower = [[0.0] * n for _ in range(n)]
    p = 2 * hurst
    for i, ti in enumerate(times):
        for j in range(i + 1):
            tj = times[j]
            cov = (ti**p + tj**p - abs(ti - tj)**p) / 2
            residual = cov - sum(lower[i][k] * lower[j][k] for k in range(j))
            lower[i][j] = sqrt(residual) if i == j else residual / lower[j][j]
    return lower


def synthetic_check(n=32, hurst=.75, draws=2000, step=2**-10):
    """Empirical check at the reference sample times of additive fractional noise."""
    lower = cholesky_factor(hurst, n)
    paths_rng = Random(262960)
    clock_rngs = {phases: Random(262960 + phases) for phases in (64, 4096)}
    ideal_products = []
    errors = {phases: [] for phases in clock_rngs}
    products = {phases: [] for phases in clock_rngs}
    cutoff = n // 2

    def product(path):
        return (path[cutoff] - path[cutoff-1]) * (path[cutoff+1] - path[cutoff])

    for _ in range(draws):
        z = [paths_rng.gauss(0, 1) for _ in range(n)]
        path = [0.0] + [sum(lower[i][j] * z[j] for j in range(i+1)) for i in range(n)]
        bins = [step * max(-4096, min(4096, floor(x / step))) for x in path]
        ideal_products.append(product(path))
        for phases, rng in clock_rngs.items():
            arrivals = [0.0]
            for _ in range(n):
                arrivals.append(arrivals[-1] + rng.gammavariate(phases, 1 / (n * phases)))
            display = [bins[bisect_right(arrivals, j / n) - 1] for j in range(n+1)]
            errors[phases].append(max(abs(x-y) for x, y in zip(path, display)))
            products[phases].append(product(display))
    expectation = (2**(2*hurst - 1) - 1) / n**(2*hurst)
    print(f"synthetic additive fBm H={hurst} snapshots={n+1} draws={draws}")
    print(f"analytic mean adjacent increment product {expectation:.8f}")
    print(f"simulated snapshot mean product {mean(ideal_products):.8f}")
    for phases in clock_rngs:
        print(f"R={phases}: mean display product {mean(products[phases]):.8f}, "
              f"mean max error at grid times {mean(errors[phases]):.8f}")


def main():
    with Path(__file__).with_name("nile.csv").open(newline="") as source:
        rows = [(int(row["year"]), Q(row["volume"])) for row in csv.DictReader(source)]
    assert [year for year, _ in rows] == list(range(1871, 1971))
    values = [value for _, value in rows]
    paths = [values[i:i+8] for i in range(len(values)-7)]
    expected = {
        (64, 700): ((7, 7, 7), "below"),
        (64, 750): ((23, 16, 23), "unresolved"),
        (64, 800): ((34, 32, 38), "above"),
        (256, 700): ((7, 7, 7), "below"),
        (256, 750): ((23, 23, 23), "above"),
        (256, 800): ((34, 34, 34), "above"),
    }
    print(f"Nile consecutive low years on {len(paths)} historical eight-year windows")
    for slices, phases, tolerance in ((64, 2048, Q(1, 25)), (256, 8192, Q(1, 100))):
        for threshold in (700, 750, 800):
            counts, bounds, failure = replay(paths, slices, phases, Q(1), 2000, tolerance, threshold)
            lo, hi = bounds
            limit = Q(1, 5)
            decision = "below" if hi < limit else "above" if limit < lo else "unresolved"
            print(f"slices/year={slices} R={phases} threshold={threshold} counts={counts} "
                  f"interval=[{outward_decimal(lo, 9)},{outward_decimal(hi, 9, upper=True)}] "
                  f"clock failure <= {outward_decimal(failure, 9, upper=True)} decision={decision}")
            assert (counts, decision) == expected[(slices, threshold)]
    synthetic_check()
    synthetic_check(n=96)


if __name__ == "__main__":
    main()

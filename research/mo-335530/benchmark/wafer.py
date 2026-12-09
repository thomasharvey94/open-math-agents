"""Sequential log-odds and exact conditional CUSUM for the NIST wafer example."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate, combinations
from math import comb


SOURCE = "https://www.itl.nist.gov/div898/handbook/pmc/section3/pmc332.htm"
DEFECTS = (
    12, 15, 8, 10, 4, 7, 16, 9, 14, 10, 5, 6, 17, 12, 22,
    8, 10, 5, 13, 11, 20, 18, 24, 15, 9, 12, 7, 13, 9, 6,
)
GROUP_SIZES = (50,) * len(DEFECTS)


def cusum_numerator(sizes, defects):
    """Maximum absolute cumulative count deviation times the total sample size."""
    n = sum(sizes)
    d = sum(defects)
    return max(
        abs(n * c - k * d)
        for k, c in zip(accumulate(sizes), accumulate(defects), strict=True)
    )


def conditional_crossing(sizes, d, threshold):
    """Conditional probability of meeting or exceeding an integer CUSUM threshold."""
    n = sum(sizes)
    if not sizes or any(size < 1 for size in sizes) or not 0 <= d <= n:
        raise ValueError("require positive group sizes and a feasible total")
    denominator = comb(n, d)
    counts = {0: 1}
    processed = 0
    for size in sizes:
        processed += size
        remaining = n - processed
        group_weights = tuple(comb(size, x) for x in range(size + 1))
        next_counts = {}
        for previous, weight in counts.items():
            lo = max(0, d - remaining - previous)
            hi = min(size, d - previous)
            for new in range(lo, hi + 1):
                cumulative = previous + new
                if abs(n * cumulative - processed * d) < threshold:
                    next_counts[cumulative] = (
                        next_counts.get(cumulative, 0) + weight * group_weights[new]
                    )
        counts = next_counts
    return Fraction(denominator - counts.get(d, 0), denominator)


def logit(p):
    return (p / (1 - p)).ln()


def logit_rows(sizes, defects):
    """Cumulative canonical estimate and its certified score approximation."""
    n = sum(sizes)
    d = sum(defects)
    with localcontext() as ctx:
        ctx.prec = 60
        p = Decimal(d) / n
        if not 0 < p < 1:
            raise ValueError("full-sample log-odds require both outcomes")
        scale = Decimal(n).sqrt()
        baseline = logit(p)
        information = p * (1 - p)
        for k, c in zip(accumulate(sizes), accumulate(defects), strict=True):
            q = Decimal(c) / k
            if not 0 < q < 1:
                yield k, c, None, None, None
                continue
            lo, hi = sorted((p, q))
            inv_curvature = min(lo * (1 - lo), hi * (1 - hi))
            lipschitz = max(abs(2 * lo - 1), abs(2 * hi - 1)) / inv_curvature**2
            exact = k * (logit(q) - baseline) / scale
            score = (Decimal(c) - k * p) / information / scale
            bound = Decimal(k) * lipschitz * (q - p)**2 / (2 * scale)
            yield k, c, exact, score, bound


def self_test():
    sizes = (2, 1, 3)
    n = sum(sizes)
    for d in range(n + 1):
        values = []
        for positions in combinations(range(n), d):
            selected = set(positions)
            groups = []
            before = 0
            for after in accumulate(sizes):
                groups.append(sum(p in selected for p in range(before, after)))
                before = after
            values.append(cusum_numerator(sizes, groups))
        for threshold in range(max(values) + 2):
            reference = Fraction(sum(v >= threshold for v in values), len(values))
            computed = conditional_crossing(sizes, d, threshold)
            if reference != computed:
                raise AssertionError((d, threshold, reference, computed))
    for _, _, exact, score, bound in logit_rows(GROUP_SIZES, DEFECTS):
        if exact is not None and abs(exact - score) > bound + Decimal("1e-55"):
            raise AssertionError((exact, score, bound))


if __name__ == "__main__":
    self_test()
    n, d = sum(GROUP_SIZES), sum(DEFECTS)
    observed = cusum_numerator(GROUP_SIZES, DEFECTS)
    probability = conditional_crossing(GROUP_SIZES, d, observed)
    rows = list(logit_rows(GROUP_SIZES, DEFECTS))
    worst = max(abs(exact - score) for _, _, exact, score, _ in rows)
    certificate = max(bound for _, _, _, _, bound in rows)
    with localcontext() as ctx:
        ctx.prec = 30
        decimal_probability = Decimal(probability.numerator) / probability.denominator
        print(f"{n} inspected chips, {d} recorded defects, pooled fraction {Decimal(d)/n:.8f}")
        print(f"Maximum absolute cumulative count deviation: {Decimal(observed)/n:.8f}")
        print(f"Exact conditional crossing probability: {decimal_probability:.12g}")
        print(f"Maximum log-odds approximation error: {worst:.8f}")
        print(f"Largest local Taylor certificate: {certificate:.8f}")

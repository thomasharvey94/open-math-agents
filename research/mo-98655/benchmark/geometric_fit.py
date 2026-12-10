"""Exact multinomial G-test bounds when infinitely many cells are pooled."""

from collections import Counter
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, lcm, prod
from time import perf_counter


def likelihood_product(counts, probability):
    """Return the positive factor in exp(G/2) × n^n, or None if it is infinite."""
    value = F(1)
    for cell, count in counts.items():
        if count < 0:
            raise ValueError("counts must be nonnegative")
        if count:
            chance = F(probability(cell))
            if not chance:
                return None
            if not 0 < chance <= 1:
                raise ValueError("cell probabilities must lie in [0,1]")
            value *= (count / chance) ** count
    return value


def pooled_enclosure(n, retained, threshold):
    """Bound the full tail probability at an original unpooled score threshold."""
    if n < 0:
        raise ValueError("sample size must be nonnegative")
    retained = [F(x) for x in retained]
    beta = 1 - sum(retained)
    if beta < 0 or any(x < 0 for x in retained):
        raise ValueError("retained masses must be nonnegative and sum to at most one")
    if threshold is None:
        return F(0), F(0)
    threshold = F(threshold)
    chances = sorted((x for x in retained if x), reverse=True)
    if beta:
        chances.append(beta)
    scale = lcm(*(x.denominator for x in chances))
    weights = [int(x * scale) for x in chances]
    tail_weight = int(beta * scale)
    normalized = threshold / scale ** n
    tn, td = normalized.numerator, normalized.denominator
    n_cells = len(weights)
    suffix = [0] * (n_cells + 1)
    min_weight = [weights[-1]] * n_cells
    for i in reversed(range(n_cells)):
        suffix[i] = suffix[i + 1] + weights[i]
        if i + 1 < n_cells:
            min_weight[i] = min(weights[i], min_weight[i + 1])

    lower = 0
    ambiguous = 0

    def visit(i, k, prefix_weight, score_num, score_den):
        nonlocal lower, ambiguous
        aggregate = suffix[i] ** k
        if not k:
            if score_num * td >= score_den * tn:
                lower += prefix_weight
            return

        # Weighted AM–GM bounds any remaining histogram below by the pooled score.
        power = k ** k
        if score_num * power * td >= score_den * aggregate * tn:
            lower += prefix_weight * aggregate
            return
        if score_num * power * td < score_den * min_weight[i] ** k * tn:
            if tail_weight:
                ambiguous += prefix_weight * (aggregate - (suffix[i] - tail_weight) ** k)
            return

        # The pooled exterior is last, so a pruned subtree still knows its tail mass.
        for count in range(k + 1):
            local_weight = weights[i] ** count
            visit(i + 1, k - count, prefix_weight * comb(k, count) * local_weight,
                  score_num * count ** count, score_den * local_weight)

    visit(0, n, 1, 1, 1)
    total = scale ** n
    return F(lower, total), F(lower + ambiguous, total)


def product_geometric(row_ratio, col_ratio):
    row_ratio, col_ratio = F(row_ratio), F(col_ratio)
    if not (0 <= row_ratio < 1 and 0 <= col_ratio < 1):
        raise ValueError("geometric ratios must lie in [0,1)")

    def probability(cell):
        i, j = cell
        return (1 - row_ratio) * (1 - col_ratio) * row_ratio ** i * col_ratio ** j

    return probability


def equality_patterns(n):
    """Restricted-growth strings encode all partitions of the sample indices."""
    if not n:
        yield ()
        return
    for prefix in equality_patterns(n - 1):
        for block in range(max(prefix, default=-1) + 2):
            yield prefix + (block,)


def half_geometric_exact(n, threshold):
    """Independent exact calibration for equal marginal geometric(1/2) laws."""
    if threshold is None:
        return F(0)
    if not n:
        return F(threshold <= 1)
    last = 0
    while 2 ** (last + 2 * n) < threshold:
        last += 1
    count = last + 2 * n - 1
    result = F(sum(comb(count, k) for k in range(2 * n)), 2 ** count)
    if not last:
        return result

    @lru_cache(maxsize=None)
    def forced_equalities(sizes):
        coefficients = [1] + [0] * (last - 1)
        for size in sizes:
            updated = [0] * last
            for current, weight in enumerate(coefficients):
                for total in range((last - 1 - current) // size + 1):
                    updated[current + size * total] += weight * (total + 1)
            coefficients = updated
        return coefficients

    patterns = sorted(equality_patterns(n), key=lambda p: len(set(p)))
    exact_counts = {}
    accepted = [0] * last
    for pattern in patterns:
        sizes = tuple(sorted(Counter(pattern).values()))
        exact = forced_equalities(sizes).copy()
        required = [(i, j) for i in range(n) for j in range(i) if pattern[i] == pattern[j]]
        for coarser, counts in exact_counts.items():
            if all(coarser[i] == coarser[j] for i, j in required):
                exact = [x - y for x, y in zip(exact, counts, strict=True)]
        exact_counts[pattern] = exact
        repeats = prod(size ** size for size in sizes)
        for total, ways in enumerate(exact):
            if 2 ** (total + 2 * n) * repeats >= threshold:
                accepted[total] += ways
    assert all(sum(counts[total] for counts in exact_counts.values()) ==
               comb(total + 2 * n - 1, 2 * n - 1) for total in range(last))
    return result + sum(F(ways, 2 ** (total + 2 * n)) for total, ways in enumerate(accepted))


def decimal_endpoint(x, digits, *, upper=False):
    scaled = x * 10 ** digits
    q, r = divmod(scaled.numerator, scaled.denominator)
    q += bool(r) and upper
    integer, remainder = divmod(q, 10 ** digits)
    return f"{integer}.{remainder:0{digits}d}"


def check_small():
    p = (F(1, 2), F(1, 3), F(1, 6))
    probability = p.__getitem__
    for n in range(4):
        words = list(product(range(3), repeat=n))
        q = [(prod(probability(i) for i in word),
              likelihood_product(Counter(word), probability)) for word in words]
        for threshold in set(score for _, score in q):
            exact = sum(weight for weight, score in q if score >= threshold)
            assert pooled_enclosure(n, p, threshold) == (exact, exact)
            previous = F(0), F(1)
            for size in range(1, len(p) + 1):
                lower, upper = pooled_enclosure(n, p[:size], threshold)
                assert previous[0] <= lower <= exact <= upper <= previous[1]
                assert upper - lower <= 1 - sum(p[:size]) ** n
                previous = lower, upper
    assert pooled_enclosure(1, (F(1),), None) == (0, 0)
    assert pooled_enclosure(1, (), F(2)) == (0, 1)
    assert half_geometric_exact(1, 32) == F(5, 16)

    half = product_geometric(F(1, 2), F(1, 2))
    two_draw_words = product(tuple(product(range(4), repeat=2)), repeat=2)
    acceptance = sum(prod(half(cell) for cell in word) for word in two_draw_words
                     if likelihood_product(Counter(word), half) < 128)
    assert half_geometric_exact(2, 128) == 1 - acceptance


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", nargs="*", type=int, default=[6, 8],
                        help="rectangle side lengths, with 6 and 8 used by default")
    cutoffs = parser.parse_args().cutoffs
    if any(cutoff <= 0 for cutoff in cutoffs):
        parser.error("cutoffs must be positive")
    check_small()
    # Counts of Phthirsp and Rhysardu in rows 1–5 of the authors' Mite/mite.txt.
    counts = Counter(((5, 3), (7, 0), (3, 1), (7, 2), (8, 9)))
    probability = product_geometric(F(1, 2), F(1, 2))
    n = counts.total()
    threshold = likelihood_product(counts, probability)
    exact = half_geometric_exact(n, threshold)
    decision_cutoff = F(1, 20)
    for cutoff in cutoffs:
        start = perf_counter()
        retained = [probability(cell) for cell in product(range(cutoff), repeat=2)]
        lower, upper = pooled_enclosure(n, retained, threshold)
        assert lower <= exact <= upper
        decision = ("reject" if upper <= decision_cutoff else
                    "do not reject" if decision_cutoff < lower else "unresolved")
        print(f"{cutoff}x{cutoff}: [{decimal_endpoint(lower, 10)}, "
              f"{decimal_endpoint(upper, 10, upper=True)}], {decision}; "
              f"{perf_counter() - start:.3f}s")
    print(f"Equal-ratio exact check: {exact} = [{decimal_endpoint(exact, 12)}, "
          f"{decimal_endpoint(exact, 12, upper=True)}]")


if __name__ == "__main__":
    main()

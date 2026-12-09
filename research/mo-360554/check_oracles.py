"""Independent finite-count checks for Poisson scan calculations."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

from short_horizon import hit_words, probability
from empty_window import empty_probability
from general.poisson_scan import scan_probability_bounds, conditional_hit_probability
from long_horizon import block_bounds
from observed_windows import attainable_widths
from piecewise import bernstein_coefficients, bounds


def directly_hits(arrivals, horizon, width, n):
    """Check every change in the count of (s, s+width], including s=0."""
    starts = {0, *arrivals, *(a - width for a in arrivals)}
    return any(sum(s < a <= s + width for a in arrivals) == n
               for s in starts if 0 <= s <= horizon - width)


def conditional_by_words(horizon_units, width_units, n, total):
    """Exact P(hit | K=total) by independent exhaustive cell/phase ordering.

    In integer time units, condition on the order of the fractional parts of
    uniform points. The integer parts in that order are independent uniform
    cell labels. All inequalities defining a hit depend only on these labels
    and the order, so equally spaced representatives give the exact answer.
    """
    scale = total + 1
    good = 0
    for cells in product(range(horizon_units), repeat=total):
        points = [scale * cell + rank for rank, cell in enumerate(cells, 1)]
        good += directly_hits(points, scale * horizon_units, scale * width_units, n)
    return Fraction(good, horizon_units**total)


def empty_by_spacings(horizon, width, total):
    """Exact P(empty window | total) by simplex inclusion-exclusion."""
    horizon, width = Fraction(horizon), Fraction(width)
    if width > horizon:
        return Fraction(0)
    if total == 0:
        return Fraction(1)
    return sum((-1)**(j+1) * comb(total+1, j) * (1 - j*width/horizon)**total
               for j in range(1, min(total+1, horizon//width)+1))


def run():
    count = 0
    for k in range(12):
        visits = [0] * (k + 1)
        for word in product((0, 1), repeat=k):
            value = word.count(0)
            visited = {value}
            for label in word:
                value += 2 * label - 1
                visited.add(value)
            for j in visited:
                visits[j] += 1
        assert visits == [hit_words(k, j) for j in range(k+1)]
        count += k + 1
    for horizon, width in [(2, 1), (3, 2), (4, 3), (3, 3), (3, 1), (5, 2)]:
        for k in range(6):
            assert conditional_by_words(horizon, width, 0, k) == empty_by_spacings(horizon, width, k)
            count += 1
            if horizon <= 2 * width:
                for n in range(k+2):
                    core = Fraction(2*width-horizon, horizon)
                    fringe = Fraction(horizon-width, horizon)
                    expected = sum(comb(k,m)*core**m*fringe**(k-m)*hit_words(k-m,n-m)
                                   for m in range(k+1))
                    assert expected == conditional_by_words(horizon, width, n, k)
                    count += 1
    assert probability(0, 2, 1, 0)[:2] == (1, 1)
    assert probability(0, 2, 1, 1)[:2] == (0, 0)
    assert probability(2, 1, 2, 0)[:2] == (0, 0)
    for horizon in [Fraction(13,4), 4, Fraction(9,2), 5]:
        for target in (0, 1, 5):
            exact = scan_probability_bounds(horizon, 1, 1, target, "1e-11")
            lo, hi = block_bounds(horizon, 1, 1, target)
            assert lo <= exact.upper and hi >= exact.lower and 0 <= lo <= hi <= 1
    for horizon, width in [(1,1), (2,1), (3,2), (8,Fraction(1,2))]:
        lo, hi = empty_probability(12, horizon, width)
        exact = scan_probability_bounds(horizon, width, 12, 0)
        assert max(lo, exact.lower) <= min(hi, exact.upper)
    traces = 0
    for size in range(5):
        for pts in combinations_with_replacement(range(5), size):
            for target in range(size+2):
                ranges = attainable_widths(pts, 4, target)
                for half in range(1, 10):
                    w = Fraction(half,2)
                    assert any(r.contains(w) for r in ranges) == directly_hits(pts, 4, w, target)
                    traces += 1
    print(f"{count} exact coefficient checks, three boundary checks and 16 interval comparisons passed.")
    print(f"{traces} observed-trace tests with ties and endpoints passed.")
    piece_checks = 0
    for q in (1, 2, 3):
        for k in range(5):
            for n in range(k+2):
                coefficients = bernstein_coefficients(q, n, k)
                for p in [Fraction(1,8), Fraction(1,2), Fraction(4,5)]:
                    width = (1-p/(q+1))/q
                    exact = conditional_hit_probability(1, width, n, k)
                    assert bounds(coefficients, p, p) == (exact, exact)
                    piece_checks += 1
    print(f"{piece_checks} independent width-polynomial comparisons passed.")


if __name__ == "__main__":
    run()

"""Fast rigorous bounds on an exact-level scan using two- and three-window blocks."""
from fractions import Fraction
from math import comb

from general.poisson_scan import scan_probability_bounds


def block_bounds(horizon, window, rate, count, local_tolerance="1e-14"):
    """Return rational bounds. The tolerance applies to the local integrals.

    The difference between the two final bounds also includes the Bonferroni
    remainder. This method is most informative for rare events.
    """
    horizon, window = Fraction(horizon), Fraction(window)
    if horizon <= 3 * window:
        exact = scan_probability_bounds(horizon, window, rate, count, local_tolerance)
        return exact.lower, exact.upper

    def local(length):
        return scan_probability_bounds(length, window, rate, count, local_tolerance)

    if window <= 0:
        raise ValueError("window length must be positive")
    full, remainder = divmod(horizon - window, window)
    short = local(2 * window)
    pair = local(3 * window)
    groups = full + bool(remainder)
    # Sum the adjacent unions and subtract each interior marginal once.
    upper = (full-1)*pair.upper - (groups-2)*short.lower
    lower = (full-1)*pair.lower - (groups-2)*short.upper
    # Non-neighboring hit events use disjoint portions of the Poisson process.
    lower -= comb(full-1, 2) * short.upper**2
    if remainder:
        last = local(window + remainder)
        last_pair = local(2 * window + remainder)
        upper += last_pair.upper
        lower += last_pair.lower - (full-1)*short.upper*last.upper

    # Every other full group is independent. The displayed rational expression
    # is a lower bound on 1-(1-p)^k and avoids raising rationals to large powers.
    disjoint = (full + 1) // 2
    independent_lower = disjoint*short.lower / (1 + (disjoint-1)*short.lower)
    return max(pair.lower, independent_lower, lower), min(Fraction(1), upper)


if __name__ == "__main__":
    import argparse
    from general.poisson_scan import ProbabilityBounds, _decimal_enclosure

    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("horizon", "window", "rate"):
        parser.add_argument(field)
    parser.add_argument("count", type=int)
    parser.add_argument("--local-tolerance", default="1e-14")
    args = parser.parse_args()
    lo, hi = block_bounds(**vars(args))
    print("[{}, {}]".format(*_decimal_enclosure(ProbabilityBounds(lo, hi, None), 14)))

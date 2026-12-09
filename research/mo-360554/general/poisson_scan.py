"""Exact conditional probabilities and rational bounds for a Poisson scan."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb, factorial, lcm
from typing import Iterator


Rational = int | str | Fraction


@dataclass(frozen=True)
class ProbabilityBounds:
    lower: Fraction
    upper: Fraction
    max_arrivals: int | None


def _fraction(value: Rational) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("pass rational input as an integer, string, or Fraction")
    return Fraction(value)


def _scan_inputs(horizon: Rational, window: Rational, count: int) -> tuple[Fraction, Fraction]:
    horizon, window = _fraction(horizon), _fraction(window)
    if horizon <= 0 or window <= 0:
        raise ValueError("horizon and window must be positive")
    if type(count) is not int or count < 0:
        raise ValueError("count must be a nonnegative integer")
    return horizon, window


def _integer_lengths(horizon: Fraction, window: Fraction) -> tuple[int, int, int]:
    denominator = lcm(horizon.denominator, window.denominator)
    return int(horizon * denominator), int(window * denominator), denominator


def _strip_totals(
    budget: int, full_strips: int, has_partial: bool, minimum: int, maximum: int,
) -> Iterator[tuple[int, ...]]:
    bases = [minimum] * full_strips + ([0] if has_partial else [])
    caps = [maximum - minimum] * full_strips + ([budget] if has_partial else [])
    remaining = budget - sum(bases)
    if remaining < 0 or maximum < minimum:
        return
    extras = [0] * len(bases)
    while True:
        yield tuple(base + extra for base, extra in zip(bases, extras))
        for j in range(len(extras) - 1, -1, -1):
            if remaining and extras[j] < caps[j]:
                extras[j] += 1
                remaining -= 1
                break
            remaining += extras[j]
            extras[j] = 0
        else:
            return


def _determinant(matrix: list[list[int]]) -> int:
    """Fraction-free Bareiss elimination with row pivoting."""
    size = len(matrix)
    previous_pivot = 1
    sign = 1
    for column in range(size - 1):
        pivot_row = next((i for i in range(column, size) if matrix[i][column]), None)
        if pivot_row is None:
            return 0
        if pivot_row != column:
            matrix[column], matrix[pivot_row] = matrix[pivot_row], matrix[column]
            sign = -sign
        pivot = matrix[column][column]
        for i in range(column + 1, size):
            for j in range(column + 1, size):
                numerator = pivot * matrix[i][j] - matrix[i][column] * matrix[column][j]
                matrix[i][j] = numerator // previous_pivot
            matrix[i][column] = 0
        previous_pivot = pivot
    return sign * matrix[-1][-1]


def _scaled_avoidance_volumes(
    horizon: int, window: int, count: int, max_arrivals: int,
    *, min_arrivals: int = 0,
) -> tuple[list[int], int]:
    """Return avoidance volumes in integer time units, times a common scale."""
    full_strips, remainder = divmod(horizon, window)
    dimension = full_strips + bool(remainder)
    entry_scale = factorial(max_arrivals)
    volume_scale = entry_scale ** dimension
    factorial_scales = [entry_scale // factorial(k) for k in range(max_arrivals + 1)]
    straight = [factor * window**k for k, factor in enumerate(factorial_scales)]
    short = [factor * remainder**k for k, factor in enumerate(factorial_scales)]

    @cache
    def short_then_long(k: int, split: int, below: bool) -> int:
        if not 0 <= k <= max_arrivals:
            return 0
        if below:
            indices = range(0, min(k + 1, split))
        else:
            indices = range(max(0, split + 1), k + 1)
        weighted_sum = sum(
            comb(k, i) * remainder**i * (window - remainder)**(k - i)
            for i in indices
        )
        return factorial_scales[k] * weighted_sum

    volumes = [0] * (max_arrivals + 1)
    for below, minimum, maximum in ((False, 0, count - 1), (True, count + 1, max_arrivals)):
        for totals in _strip_totals(max_arrivals, full_strips, bool(remainder), minimum, maximum):
            arrivals = sum(totals)
            if arrivals < min_arrivals:
                continue
            starts = [0]
            for total in totals[:-1]:
                starts.append(starts[-1] + total - count)
            ends = [start + total for start, total in zip(starts, totals)]
            if remainder:
                barrier = ends[-1]
                matrix = [
                    [short_then_long(end - start, barrier - start, below) for start in starts]
                    for end in ends[:-1]
                ]
                matrix.append([
                    short[barrier - start] if 0 <= barrier - start <= max_arrivals else 0
                    for start in starts
                ])
            else:
                matrix = [
                    [straight[end - start] if 0 <= end - start <= max_arrivals else 0 for start in starts]
                    for end in ends
                ]
            volumes[arrivals] += _determinant(matrix)
    return volumes, volume_scale


def _empty_window_conditional(horizon: int, window: int, arrivals: int) -> Fraction:
    if arrivals == 0:
        return Fraction(1)
    max_gaps = min(arrivals + 1, (horizon - 1) // window)
    numerator = sum(
        (-1) ** (gaps + 1) * comb(arrivals + 1, gaps) * (horizon - gaps * window) ** arrivals
        for gaps in range(1, max_gaps + 1)
    )
    return Fraction(numerator, horizon**arrivals)


def conditional_hit_probability(
    horizon: Rational, window: Rational, count: int, arrivals: int,
) -> Fraction:
    """Return the exact probability given the total number of arrivals."""
    horizon, window = _scan_inputs(horizon, window, count)
    if type(arrivals) is not int or arrivals < 0:
        raise ValueError("arrivals must be a nonnegative integer")
    if window > horizon or count > arrivals:
        return Fraction(0)
    if window == horizon:
        return Fraction(count == arrivals)
    horizon_units, window_units, _ = _integer_lengths(horizon, window)
    if count == 0:
        return _empty_window_conditional(horizon_units, window_units, arrivals)
    volumes, scale = _scaled_avoidance_volumes(
        horizon_units, window_units, count, arrivals, min_arrivals=arrivals,
    )
    return 1 - Fraction(volumes[arrivals] * factorial(arrivals), scale * horizon_units**arrivals)


def _poisson_series(
    mean: Fraction, tolerance: Fraction,
) -> tuple[list[Fraction], Fraction, Fraction]:
    terms = [Fraction(1)]
    total = terms[0]
    while True:
        next_term = terms[-1] * mean / len(terms)
        ratio = mean / (len(terms) + 1)
        if ratio < 1:
            tail_bound = next_term / (1 - ratio)
            if tail_bound <= tolerance * (total + tail_bound):
                return terms, total, tail_bound
        terms.append(next_term)
        total += next_term


def scan_probability_bounds(
    horizon: Rational, window: Rational, rate: Rational, count: int,
    tolerance: Rational = "1e-12",
) -> ProbabilityBounds:
    """Enclose the probability that some length-window interval has count arrivals.

    Endpoints are exact fractions and their difference is at most tolerance.
    max_arrivals is the Poisson truncation cutoff, or None for a deterministic result.
    """
    horizon, window = _scan_inputs(horizon, window, count)
    rate, tolerance = _fraction(rate), _fraction(tolerance)
    if rate < 0:
        raise ValueError("rate must be nonnegative")
    if not 0 < tolerance < 1:
        raise ValueError("tolerance must be between zero and one")
    if window > horizon or rate == 0:
        value = Fraction(window <= horizon and count == 0)
        return ProbabilityBounds(value, value, None)

    terms, total, tail_bound = _poisson_series(rate * horizon, tolerance)
    max_arrivals = len(terms) - 1
    if window == horizon:
        if count > max_arrivals:
            return ProbabilityBounds(
                Fraction(0), tail_bound / (total + tail_bound), max_arrivals,
            )
        return ProbabilityBounds(
            terms[count] / (total + tail_bound), terms[count] / total, max_arrivals,
        )
    if count > max_arrivals:
        hit = Fraction(0)
    else:
        horizon_units, window_units, denominator = _integer_lengths(rate * horizon, rate * window)
        if count == 0:
            hit = sum(
                (term * _empty_window_conditional(horizon_units, window_units, arrivals)
                 for arrivals, term in enumerate(terms)),
                start=Fraction(0),
            )
        else:
            volumes, scale = _scaled_avoidance_volumes(
                horizon_units, window_units, count, max_arrivals, min_arrivals=count,
            )
            miss = sum(
                (Fraction(volumes[arrivals], scale * denominator**arrivals)
                 for arrivals in range(count, max_arrivals + 1)),
                start=Fraction(0),
            )
            hit = sum(terms[count:]) - miss

    normalizer = total + tail_bound
    return ProbabilityBounds(hit / normalizer, (hit + tail_bound) / normalizer, max_arrivals)


def _decimal_enclosure(bounds: ProbabilityBounds, places: int) -> tuple[str, str]:
    multiplier = 10**places
    lower = bounds.lower.numerator * multiplier // bounds.lower.denominator
    upper = -((-bounds.upper.numerator * multiplier) // bounds.upper.denominator)

    def display(value: int) -> str:
        units, decimals = divmod(value, multiplier)
        return f"{units}.{decimals:0{places}d}" if places else str(units)

    return display(lower), display(upper)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("horizon")
    parser.add_argument("window")
    parser.add_argument("rate")
    parser.add_argument("count", type=int)
    parser.add_argument("--tolerance", default="1e-12")
    parser.add_argument("--places", type=int, default=14)
    parser.add_argument("--fractions", action="store_true")
    args = parser.parse_args()
    if args.places < 0:
        parser.error("--places must be nonnegative")
    try:
        bounds = scan_probability_bounds(
            args.horizon, args.window, args.rate, args.count, args.tolerance,
        )
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    lower, upper = (bounds.lower, bounds.upper) if args.fractions else _decimal_enclosure(bounds, args.places)
    print(f"[{lower}, {upper}]")
    if bounds.max_arrivals is not None:
        print(f"Poisson truncation retains up to {bounds.max_arrivals} arrivals.")


if __name__ == "__main__":
    main()

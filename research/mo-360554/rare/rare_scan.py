"""Certified long-horizon bounds for an exact-count Poisson scan."""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice
from typing import Iterator, Sequence

from general.poisson_scan import (
    ProbabilityBounds,
    Rational,
    _decimal_enclosure,
    _fraction,
    _scan_inputs,
    scan_probability_bounds,
)


@dataclass(frozen=True)
class RareScanBounds:
    lower: Fraction
    upper: Fraction
    full_slabs: int
    retained_runs: int


@dataclass(frozen=True)
class _Interval:
    lower: int
    upper: int

    @staticmethod
    def enclosing(lower: Fraction, upper: Fraction, scale: int) -> _Interval:
        return _Interval(
            lower.numerator * scale // lower.denominator,
            -((-upper.numerator * scale) // upper.denominator),
        )

    def __add__(self, other: _Interval) -> _Interval:
        return _Interval(self.lower + other.lower, self.upper + other.upper)

    def __sub__(self, other: _Interval) -> _Interval:
        return _Interval(self.lower - other.upper, self.upper - other.lower)

    def nonnegative_product(self, other: _Interval, scale: int) -> _Interval:
        return _Interval(
            self.lower * other.lower // scale,
            _multiply_up(self.upper, other.upper, scale),
        )

    def probability(self, cap: int) -> _Interval:
        clipped = _Interval(max(0, self.lower), min(cap, self.upper))
        if clipped.lower > clipped.upper:
            raise ArithmeticError("inconsistent probability enclosures")
        return clipped


def _multiply_up(left: int, right: int, scale: int) -> int:
    return (left * right + scale - 1) // scale


def _run_caps(p_upper: int, scale: int) -> Iterator[int]:
    power = scale
    while True:
        power = _multiply_up(power, p_upper, scale)
        yield power
        yield power


def _retained_sum(
    previous: Sequence[_Interval] | deque[_Interval], runs: Sequence[_Interval], scale: int,
) -> _Interval:
    enclosure = previous[-1]
    multipliers = islice(reversed(previous), 1, None)
    for j, (run, multiplier) in enumerate(zip(runs, multipliers), 1):
        term = run.nonnegative_product(multiplier, scale)
        enclosure = enclosure - term if j % 2 else enclosure + term
    return enclosure


def _infer_run(
    miss: _Interval, previous: Sequence[_Interval], runs: Sequence[_Interval],
    cap: int, scale: int,
) -> _Interval:
    retained = _retained_sum(previous, runs, scale)
    residual = retained - miss if len(runs) % 2 == 0 else miss - retained
    return residual.probability(cap)


def rare_scan_bounds(
    horizon: Rational, window: Rational, rate: Rational, count: int,
    rank: int = 3, local_tolerance: Rational = "1e-14", grid_places: int = 18,
) -> RareScanBounds:
    """Bound the full scan using consecutive hit probabilities through `rank`.

    The tolerance applies to the local determinant integrations. The overall
    width also includes omitted run probabilities and interval propagation.
    """
    horizon, window = _scan_inputs(horizon, window, count)
    rate, local_tolerance = _fraction(rate), _fraction(local_tolerance)
    if rate < 0:
        raise ValueError("rate must be nonnegative")
    if not 0 < local_tolerance < 1:
        raise ValueError("local tolerance must be between zero and one")
    if type(rank) is not int or rank < 1:
        raise ValueError("rank must be a positive integer")
    if type(grid_places) is not int or grid_places < 0:
        raise ValueError("grid places must be a nonnegative integer")

    full, remainder = divmod(max(Fraction(0), horizon - window), window)
    total_slabs = full + bool(remainder)
    if rate == 0 or total_slabs <= rank:
        result = scan_probability_bounds(horizon, window, rate, count, local_tolerance)
        return RareScanBounds(result.lower, result.upper, full, 0)

    scale = 10**grid_places
    one = _Interval(scale, scale)

    def observed_miss(length: Fraction) -> _Interval:
        result = scan_probability_bounds(length, window, rate, count, local_tolerance)
        return _Interval.enclosing(1 - result.upper, 1 - result.lower, scale)

    first_miss = observed_miss(2 * window)
    first_hit = one - first_miss
    if first_hit.lower == scale or first_hit.upper == 0:
        value = Fraction(first_hit.lower, scale)
        return RareScanBounds(value, value, full, 1)

    cap_iterator = _run_caps(first_hit.upper, scale)
    run_caps = list(islice(cap_iterator, rank))
    calibrated = [one, one]
    runs = []
    for j, cap in enumerate(run_caps, 1):
        miss = first_miss if j == 1 else observed_miss((j + 1) * window)
        runs.append(_infer_run(miss, calibrated, runs, cap, scale))
        calibrated.append(miss)

    partial_runs = []
    if remainder:
        for j, cap in enumerate(run_caps, 1):
            miss = observed_miss(j * window + remainder)
            partial_runs.append(_infer_run(miss, calibrated[:j + 1], partial_runs, cap, scale))

    previous = deque(calibrated, maxlen=rank + 2)
    omitted_odd = omitted_even = 0
    disjoint_cap = scale
    for _ in range((rank + 1) // 2):
        disjoint_cap = _multiply_up(disjoint_cap, first_miss.upper, scale)

    for j in range(rank + 1, total_slabs + 1):
        new_cap = next(cap_iterator)
        if j % 2:
            omitted_odd += new_cap
        else:
            omitted_even += new_cap
        if j <= full and j % 2:
            disjoint_cap = _multiply_up(disjoint_cap, first_miss.upper, scale)
        active_runs = partial_runs if j > full else runs
        retained = _retained_sum(previous, active_runs, scale)
        expanded = _Interval(retained.lower - omitted_odd, retained.upper + omitted_even)
        previous.append(expanded.probability(min(previous[-1].upper, disjoint_cap)))

    hit = one - previous[-1]
    return RareScanBounds(Fraction(hit.lower, scale), Fraction(hit.upper, scale), full, rank)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("horizon")
    parser.add_argument("window")
    parser.add_argument("rate")
    parser.add_argument("count", type=int)
    parser.add_argument("--rank", type=int, default=3)
    parser.add_argument("--local-tolerance", default="1e-14")
    parser.add_argument("--grid-places", type=int, default=18)
    parser.add_argument("--places", type=int, default=14)
    args = parser.parse_args()
    if args.places < 0:
        parser.error("--places must be nonnegative")
    try:
        bounds = rare_scan_bounds(
            args.horizon, args.window, args.rate, args.count,
            args.rank, args.local_tolerance, args.grid_places,
        )
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    lower, upper = _decimal_enclosure(ProbabilityBounds(bounds.lower, bounds.upper, None), args.places)
    print(f"[{lower}, {upper}]")
    print(f"Full start slabs {bounds.full_slabs}. Retained run orders {bounds.retained_runs}.")


if __name__ == "__main__":
    main()

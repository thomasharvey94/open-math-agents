"""Exact admissible widths for a recorded trace and a probability sensitivity bound."""
from fractions import Fraction
from dataclasses import dataclass


@dataclass(frozen=True)
class WidthInterval:
    """The left end is open. The right end is included only when indicated."""
    left: Fraction
    right: Fraction
    right_closed: bool

    def contains(self, width):
        return self.left < width and (width < self.right or self.right_closed and width == self.right)


def attainable_widths(arrivals, horizon, target):
    """Widths w>0 for which some (s,s+w] inside [0,T] contains exactly target."""
    horizon = Fraction(horizon)
    points = sorted(map(Fraction, arrivals))
    if horizon < 0 or any(x < 0 or x > horizon for x in points):
        raise ValueError("All points must belong to [0,horizon]")
    if type(target) is not int or target < 0:
        raise ValueError("Target must be a nonnegative integer")
    # No admissible window can contain a point at time zero.
    points = [x for x in points if x > 0]
    count = len(points)
    intervals = []
    for start in range(count-target+1):
        stop = start+target
        prior = points[start-1] if start else Fraction(0)
        following = points[stop] if stop < count else horizon
        if target:
            first, last = points[start], points[stop-1]
            if prior == first or (stop < count and last == following):
                continue
            minimum = last-first
        else:
            minimum = Fraction(0)
        maximum = following-prior
        if minimum < maximum:
            intervals.append(WidthInterval(minimum, maximum, stop == count))
    merged = []
    for item in sorted(intervals, key=lambda x: (x.left, x.right)):
        if not merged or merged[-1].right < item.left or (
                merged[-1].right == item.left and not merged[-1].right_closed):
            merged.append(item)
            continue
        previous = merged[-1]
        if previous.right <= item.right:
            closed = item.right_closed or (previous.right == item.right and previous.right_closed)
            merged[-1] = WidthInterval(previous.left, item.right, closed)
    return tuple(merged)


def width_error_bound(horizon, a, b, *, rate=None, arrivals=None):
    """Uniform bound on |P(hit at width a) - P(hit at width b)|, 0<a<=b<T.

    Give a constant Poisson rate, or condition on a known total arrival count.
    """
    horizon, a, b = map(Fraction, (horizon, a, b))
    if not 0 < a <= b < horizon:
        raise ValueError("Require an interior width interval 0 < a <= b < T")
    if (rate is None) == (arrivals is None):
        raise ValueError("Supply exactly one of rate or conditional total arrivals")
    if rate is not None:
        rate = Fraction(rate)
        if rate < 0:
            raise ValueError("Poisson rate must be nonnegative")
        endpoint_density = 2*rate
        pair_density_factor = rate**2
    else:
        if type(arrivals) is not int or arrivals < 0:
            raise ValueError("Total arrivals must be a nonnegative integer")
        endpoint_density = 2*arrivals/horizon
        pair_density_factor = arrivals*(arrivals-1)/horizon**2
    return min(Fraction(1), (b-a)*(endpoint_density + pair_density_factor*(horizon-(a+b)/2)))

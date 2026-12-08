"""Verify a tighter LJ8 sublevel diameter using exact rational arithmetic."""

from fractions import Fraction
from functools import lru_cache
import json


LJ6_LOWER = Fraction(-3267, 257)
LJ7_LOWER = Fraction("-16.5053841681")
ENERGY_CUTOFF = Fraction("-19.821489187")
MIN_SEPARATION = Fraction("0.8364")

UNIT = 100_000
OLD_DIAMETER = 248_270
DIAMETER = 238_500
BALLS = [
    (2, 92_500, Fraction("-1.1504")),
    (3, 90_000, Fraction("-1.1247")),
]


def potential(squared_distance):
    inverse_sixth = squared_distance ** -3
    return inverse_sixth * (inverse_sixth - 2)


def star_lower_bound(diameter, bins):
    """Bound the sum of two pair energies when their distances sum to at least diameter."""
    width = (diameter - 2) / bins
    edge_values = [potential((1 + width * j) ** 2) for j in range(bins)]
    return min(left + right for left, right in zip(edge_values, reversed(edge_values)))


@lru_cache(maxsize=8192)
def potential_at_grid_squared(squared_grid_distance):
    return potential(Fraction(squared_grid_distance, UNIT ** 2))


def interval_potential(low, high):
    """Bound the pair potential on an interval of squared grid distances."""
    equilibrium = UNIT ** 2
    if high < equilibrium:
        return potential_at_grid_squared(high)
    if low > equilibrium:
        return potential_at_grid_squared(low)
    return Fraction(-1)


def check_ball(point_count, center, star_threshold):
    """Enclose all smaller star energies in a ball too small for point_count atoms."""
    limit_squared = Fraction(point_count - 1, 2 * point_count) * (MIN_SEPARATION * UNIT) ** 2
    boxes = [(0, (OLD_DIAMETER + 1) // 2, 0, OLD_DIAMETER)]
    excluded = contained = 0
    while boxes:
        t_low, t_high, w_low, w_high = boxes.pop()
        radius_sq = max((t_low - center) ** 2, (t_high - center) ** 2) + w_high ** 2
        if radius_sq <= limit_squared:
            contained += 1
            continue

        left = interval_potential(t_low ** 2 + w_low ** 2, t_high ** 2 + w_high ** 2)
        far_axial_low = max(DIAMETER - t_high, t_low, DIAMETER // 2)
        right = interval_potential(
            far_axial_low ** 2 + w_low ** 2,
            (OLD_DIAMETER - t_low) ** 2 + w_high ** 2,
        )
        if left + right >= star_threshold:
            excluded += 1
            continue

        t_width = t_high - t_low
        w_width = w_high - w_low
        if t_width >= w_width and t_width >= 2:
            middle = (t_low + t_high) // 2
            boxes.extend([(t_low, middle, w_low, w_high), (middle, t_high, w_low, w_high)])
        elif w_width >= 2:
            middle = (w_low + w_high) // 2
            boxes.extend([(t_low, t_high, w_low, middle), (t_low, t_high, middle, w_high)])
        else:
            raise ValueError(f"Could not certify box {(t_low, t_high, w_low, w_high)}")
    return excluded, contained


def check():
    old_diameter = Fraction(OLD_DIAMETER, UNIT)
    diameter = Fraction(DIAMETER, UNIT)
    assert 2 < diameter < old_diameter
    assert 0 < MIN_SEPARATION < 1
    old_energy = LJ6_LOWER + potential(old_diameter ** 2) + 6 * star_lower_bound(old_diameter, 1024)
    assert old_energy > ENERGY_CUTOFF
    assert potential(MIN_SEPARATION ** 2) > ENERGY_CUTOFF - LJ7_LOWER + 6

    boxes = [check_ball(*ball) for ball in BALLS]
    universal_star = star_lower_bound(diameter, 16_384)
    first_threshold, second_threshold = [ball[2] for ball in BALLS]
    assert universal_star < first_threshold < second_threshold
    # Across both half-spaces, at most two stars fall below the first threshold
    # and at most four fall below the second.
    new_energy = LJ6_LOWER + potential(diameter ** 2) + 2 * (universal_star + first_threshold + second_threshold)
    assert new_energy > ENERGY_CUTOFF

    # Print margins rounded down for readability after making exact comparisons.
    scale = 10 ** 9
    return {
        "energy_cutoff": str(ENERGY_CUTOFF),
        "diameter_strict_upper": str(diameter),
        "old_energy_margin_lower": str(Fraction((old_energy - ENERGY_CUTOFF) * scale // 1, scale)),
        "new_energy_margin_lower": str(Fraction((new_energy - ENERGY_CUTOFF) * scale // 1, scale)),
        "boxes_excluded_and_in_ball": boxes,
    }


if __name__ == "__main__":
    print(json.dumps(check()))

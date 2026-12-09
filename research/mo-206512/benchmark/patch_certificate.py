"""Exact rational Poincare certificate for a finite union of open boxes."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def lengths(box):
    return tuple(hi - lo for lo, hi in box)


def overlap(left, right):
    return prod(max(F(0), min(b, d) - max(a, c))
                for (a, b), (c, d) in zip(left, right, strict=True))


def patch_weights(boxes):
    """Return multipliers of the local variances, using shortest resistance paths."""
    n = len(boxes)
    volumes = [prod(lengths(box)) for box in boxes]
    total = sum(volumes)
    route = {(i, i): (F(0), (i,)) for i in range(n)}
    for i, j in combinations(range(n), 2):
        common = overlap(boxes[i], boxes[j])
        if common:
            resistance = 2 / common - 1 / volumes[i] - 1 / volumes[j]
            route[i, j] = resistance, (i, j)
            route[j, i] = resistance, (j, i)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if (i, k) in route and (k, j) in route:
                    left, prefix = route[i, k]
                    right, suffix = route[k, j]
                    if (i, j) not in route or left + right < route[i, j][0]:
                        route[i, j] = left + right, prefix + suffix[1:]
    weights = [F(1) for _ in boxes]
    for i, j in combinations(range(n), 2):
        if (i, j) not in route:
            raise ValueError("the positive-volume overlap graph must be connected")
        resistance, path = route[i, j]
        increment = volumes[i] * volumes[j] * resistance / total
        for left, right in zip(path, path[1:]):
            weights[left] += increment
            weights[right] += increment
    return weights


def max_occupancy(boxes, weights):
    """The endpoints partition space into open cells of constant membership."""
    axes = []
    for bounds in zip(*boxes, strict=True):
        endpoints = sorted({endpoint for pair in bounds for endpoint in pair})
        axes.append(tuple((lo + hi) / 2 for lo, hi in zip(endpoints, endpoints[1:])))
    return max(sum(weight for box, weight in zip(boxes, weights, strict=True)
                   if all(lo < x < hi for x, (lo, hi) in zip(point, box, strict=True)))
               for point in product(*axes))


def squared_constant_times_pi_squared(boxes):
    """Return a rational B such that C² ≤ B/π² and the gap is ≥ π²/B."""
    boxes = list(dict.fromkeys(tuple((F(lo), F(hi)) for lo, hi in box)
                              for box in boxes))
    if (not boxes or not boxes[0] or any(len(box) != len(boxes[0]) for box in boxes)
            or any(lo >= hi for box in boxes for lo, hi in box)):
        raise ValueError("supply nonempty boxes of the same positive dimension")
    local = patch_weights(boxes)
    weights = [factor * max(lengths(box)) ** 2
               for factor, box in zip(local, boxes, strict=True)]
    return max_occupancy(boxes, weights)


def dumbbell(width):
    width = F(width)
    if not 0 < width <= 1:
        raise ValueError("the neck width must be in (0,1]")
    return [((0, 1), (0, 1)), ((2, 3), (0, 1)),
            ((F(3, 4), F(9, 4)), ((1 - width) / 2, (1 + width) / 2))]


def arctan_sum(x, terms):
    return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(terms))


def decimal_endpoint(x, *, upper=False, digits=8):
    units = x * 10 ** digits
    whole = -((-units.numerator) // units.denominator) if upper else (
        units.numerator // units.denominator)
    integer, remainder = divmod(whole, 10 ** digits)
    return f"{integer}.{remainder:0{digits}d}"


def main():
    pi_lower = F(314159, 100000)
    # Machin's formula and alternating arctangent series.
    assert 16 * arctan_sum(F(1, 5), 6) - 4 * arctan_sum(F(1, 239), 3) > pi_lower
    pi_sq_lower = pi_lower ** 2
    l_shape = [((0, 2), (0, 1)), ((0, 1), (0, 2))]
    assert squared_constant_times_pi_squared([((0, 2), (0, 1))]) == 4
    assert squared_constant_times_pi_squared(l_shape) == 16
    assert squared_constant_times_pi_squared(l_shape[::-1]) == 16
    assert squared_constant_times_pi_squared(l_shape + l_shape) == 16
    try:
        squared_constant_times_pi_squared([((0, 1),), ((1, 2),)])
    except ValueError:
        pass
    else:
        raise AssertionError("touching endpoints do not connect open boxes")
    print(f"L-shape: lambda_1 >= {decimal_endpoint(pi_sq_lower / 16)}, <= 2.40000000")
    for width in (F(1, 2), F(1, 10), F(1, 50), F(1, 250)):
        certificate = squared_constant_times_pi_squared(dumbbell(width))
        assert certificate == (484 / width - 27) / 12
        lower = pi_sq_lower / certificate
        upper = 4 * width / (2 + width / 3)
        assert 0 < lower <= upper
        print(f"Neck {str(width):>5}: lambda_1 >= {decimal_endpoint(lower)}, "
              f"<= {decimal_endpoint(upper, upper=True)}, C^2*pi^2 <= {certificate}")


if __name__ == "__main__":
    main()

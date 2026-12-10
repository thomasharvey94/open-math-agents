"""Exact replay of an image-motion certificate with quantized observations."""
from fractions import Fraction as F
from itertools import product
from math import sqrt


OFFSETS = tuple(product(range(-2, 3), repeat=2))
MOTION = (F(1, 5), F(-3, 20))
RADIUS = F(1, 4)


def image(x, y, kind):
    if kind == "corner":
        return 108 + 7*x - 5*y + (5*x*x + 4*x*y + 8*y*y)/2
    if kind == "near-edge":
        return 108 + 7*x + (5*x*x + F(1, 4)*y*y)/2
    if kind == "edge":
        return 108 + 7*x + 5*x*x/2
    raise ValueError(kind)


def frame(x, y, kind, shifted=False):
    x, y = F(x), F(y)
    if shifted:
        x, y = x - MOTION[0], y - MOTION[1]
    value = image(x, y, kind)
    assert 0 <= value <= 255  # No clipping in the 8-bit synthetic frames.
    return round(value)


def check(kind):
    rows = []
    for x, y in OFFSETS:
        a = F(frame(x+1, y, kind) - frame(x-1, y, kind), 2)
        b = F(frame(x, y+1, kind) - frame(x, y-1, kind), 2)
        change = frame(x, y, kind) - frame(x, y, kind, True)
        rows.append((a, b, change))
    xx = sum(a*a for a, b, t in rows)
    xy = sum(a*b for a, b, t in rows)
    yy = sum(b*b for a, b, t in rows)
    xt = sum(a*t for a, b, t in rows)
    yt = sum(b*t for a, b, t in rows)
    det, trace = xx*yy - xy**2, xx+yy
    if det == 0:
        return None
    estimate = ((yy*xt-xy*yt)/det, (xx*yt-xy*xt)/det)
    # Central differences are exact before quantization for these quadratics.
    # Each observed amplitude error is <= 1/2. A two-frame difference has
    # error <= 1. Each derivative coordinate has error <= 1/2, giving a
    # Euclidean gradient error <= sqrt(1/2) < 71/100.
    curvature = 9 if kind == "corner" else 5
    residual_max = 1 + F(71, 100)*RADIUS + curvature*RADIUS**2/2
    assert all(abs(t-a*MOTION[0]-b*MOTION[1]) <= residual_max for a, b, t in rows)
    error_squared = sum((a-b)**2 for a,b in zip(estimate, MOTION))
    bound_squared = len(rows)*residual_max**2*trace/det
    assert error_squared <= bound_squared
    return estimate, error_squared, bound_squared, det / trace


if __name__ == "__main__":
    assert sum(t*t for t in MOTION) == RADIUS**2
    for kind in ("corner", "near-edge", "edge"):
        result = check(kind)
        if result is None:
            print(kind, "singular gradient matrix")
        else:
            estimate, err, bound, strength = result
            print(kind, "estimate", tuple(round(float(z), 6) for z in estimate),
                  "error", round(sqrt(err), 6), "certified upper", round(sqrt(bound), 6),
                  "lower bound on weakest eigenvalue", round(float(strength), 5))

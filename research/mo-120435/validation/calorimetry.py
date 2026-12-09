"""Axial end-plate calorimetry for a sealed, constant-area cell. SI units."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import pi


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        for name in ("lo", "hi"):
            object.__setattr__(self, name, Q(getattr(self, name)))
        if self.lo > self.hi:
            raise ValueError("interval endpoints in reverse order")

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        values = [x * y for x, y in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(values), max(values))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ValueError("divisor includes zero")
        return self * Interval(1 / other.hi, 1 / other.lo)


def point(value):
    return Interval(value, value)


def near(value, error):
    value, error = Q(value), Q(error)
    return Interval(value - error, value + error)


PI = Interval("3.14159265358979323846264338327950288",
              "3.14159265358979323846264338327950289")


def conduction_power(diameter, height, conductivity, delta_temperature):
    if min(x.lo for x in (diameter, height, conductivity, delta_temperature)) <= 0:
        raise ValueError("all physical scales must have strictly positive lower endpoints")
    area = PI * diameter * diameter / point(4)
    return conductivity * area * delta_temperature / height


def orientation_pair(stable_start, unstable_a, unstable_b, stable_end,
                     second_difference_bound, orientation_bias_bound):
    """Excess fluid power in W from four equally spaced steady readings.

    Bounds on both second differences of the common background and on the
    additional orientation-dependent power are supplied in W.
    """
    drift = Q(second_difference_bound)
    bias = Q(orientation_bias_bound)
    if min(drift, bias) < 0:
        raise ValueError("error bounds must be nonnegative")
    contrast = ((unstable_a - stable_start) + (unstable_b - stable_end)) / point(2)
    return contrast + near(0, drift + bias)


def nusselt(excess, base):
    if base.lo <= 0:
        raise ValueError("positive reference conduction power required")
    return point(1) + excess / base


def sharp_orientation_pair(readings, second_difference_bound, orientation_bias_bound):
    """Exact feasible excess-power interval, or None when the drift model fails."""
    if len(readings) != 4:
        raise ValueError("four readings required")
    drift, bias = Q(second_difference_bound), Q(orientation_bias_bound)
    if min(drift, bias) < 0:
        raise ValueError("error bounds must be nonnegative")
    centers = [(v.hi+v.lo)/2 for v in readings]
    widths = [(v.hi-v.lo)/2 for v in readings]
    a, b, c, d = centers
    observation = (-a+2*b-c, -b+2*c-d)
    generators = [(i*w, j*w) for (i,j),w in zip([(-1,0),(2,-1),(-1,2),(0,-1)],widths)]
    generators += [(drift,0),(0,drift),(bias,bias)]
    # Edge directions of a planar zonotope are its segment directions.
    normals = {(1,0),(0,1),(1,-1)}
    normals.update((-j,i) for i,j in generators if i or j)
    lower, upper = None, None
    for i,j in normals:
        support = sum(abs(i*x+j*y) for x,y in generators)
        center = i*observation[0]+j*observation[1]
        if i+j == 0:
            if abs(center) > support:
                return None
            continue
        endpoints = [(center+sign*support)/(i+j) for sign in (-1,1)]
        lower = min(endpoints) if lower is None else max(lower,min(endpoints))
        upper = max(endpoints) if upper is None else min(upper,max(endpoints))
    return Interval(lower,upper) if lower <= upper else None


def source_geometry():
    aspect, gr_d = 0.07, 417200
    gr_h = gr_d / aspect**3
    return {"diameter_m": .5 * aspect, "Gr_height": gr_h,
            "external_geometry_threshold": 35 / gr_h**.25,
            "Ra_height_if_Pr_7": 7 * gr_h,
            "sufficient_energy_threshold": pi**4 * (1 + aspect**-2)**2}


if __name__ == "__main__":
    base = conduction_power(point(".035"), point(".50"), point(".60"), point("12"))
    excess = orientation_pair(near(".405", ".0005"), near(".449", ".0005"),
                              near(".452", ".0005"), near(".414", ".0005"),
                              ".0003", ".0005")
    possible = nusselt(excess, base)
    print(source_geometry())
    print("Illustrative conduction power (W):", float(base.lo))
    print("Synthetic excess (W):", float(excess.lo), float(excess.hi))
    print("Synthetic Nu interval:", float(possible.lo), float(possible.hi))

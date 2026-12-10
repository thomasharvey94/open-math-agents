"""Certified finite-volume cooling profiles and an independent continuum check."""

from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import ceil


class Enthalpy:
    """Continuous piecewise-affine transformed enthalpy with two breakpoints."""

    def __init__(self, solidus, liquidus, phase_slope):
        self.solidus = F(solidus)
        self.liquidus = F(liquidus)
        self.phase_slope = F(phase_slope)
        if not (self.solidus < self.liquidus and self.phase_slope > 0):
            raise ValueError("use ordered phase boundaries and a positive phase slope")

    def __call__(self, temperature):
        liquid_interval = min(max(temperature - self.solidus, 0), self.liquidus - self.solidus)
        return temperature + (self.phase_slope - 1) * liquid_interval

    def inverse_diagonal(self, distance, value):
        """Solve T + distance H(T) = value exactly on the appropriate segment."""
        solid = self.solidus + distance * self(self.solidus)
        liquid = self.liquidus + distance * self(self.liquidus)
        if value <= solid:
            return value / (1 + distance)
        if value <= liquid:
            return self.solidus + (value - solid) / (1 + distance * self.phase_slope)
        return self.liquidus + (value - liquid) / (1 + distance)


def profile_at_flux(enthalpy, distances, right, flux):
    values = [right]
    for distance in reversed(distances):
        values.append(enthalpy.inverse_diagonal(distance, values[-1] + distance * flux))
    return tuple(reversed(values))


def finite_volume_bracket(enthalpy, cells, left, right, steps=42):
    if not (cells > 0 and left > right and steps >= 0):
        raise ValueError("use positive cell count and a hotter left boundary")
    half = F(1, 2 * cells)
    spacing = (half,) + (2 * half,) * (cells - 1) + (half,)
    low = enthalpy(right)
    high = enthalpy(left) + left - right
    low_profile = profile_at_flux(enthalpy, spacing, right, low)
    high_profile = profile_at_flux(enthalpy, spacing, right, high)
    assert low_profile[0] <= left <= high_profile[0]
    for _ in range(steps):
        mid = (low + high) / 2
        profile = profile_at_flux(enthalpy, spacing, right, mid)
        if profile[0] < left:
            low, low_profile = mid, profile
        else:
            high, high_profile = mid, profile
    assert low_profile[0] <= left <= high_profile[0]
    assert all(0 <= hi - lo <= high - low
               for lo, hi in zip(low_profile, high_profile, strict=True))
    return (low, high), tuple(zip(low_profile[1:-1], high_profile[1:-1], strict=True))


def jacobi_bracket(enthalpy, cells, left, right, tolerance, max_iterations=5000):
    grid = 10 ** 12
    low = (right,) * cells
    high = (left,) * cells
    conductance = [F(2 * cells)] + [F(cells)] * (cells - 1) + [F(2 * cells)]

    def step(values, *, upper):
        field = (left,) + values + (right,)
        estimates = []
        for i, (dl, dr) in enumerate(zip(conductance, conductance[1:]), start=1):
            capacity = dl + dr
            rhs = dl * field[i - 1] + dr * field[i + 1] + enthalpy(field[i - 1])
            rounded = grid * enthalpy.inverse_diagonal(1 / capacity, rhs / capacity)
            quotient, remainder = divmod(rounded.numerator, rounded.denominator)
            estimates.append(F(quotient + (upper and bool(remainder)), grid))
        return tuple(estimates)

    for iterations in range(1, max_iterations + 1):
        low = tuple(map(max, low, step(low, upper=False)))
        high = tuple(map(min, high, step(high, upper=True)))
        width = max(hi - lo for lo, hi in zip(low, high, strict=True))
        if width <= tolerance:
            return iterations, tuple(zip(low, high, strict=True))
    raise RuntimeError("target bracket width was not reached")


def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def width_upper(x):
    power = F(10) ** (decimal(x).adjusted() - 3)
    return f"{decimal(ceil(x / power) * power):.3e}"


def continuum_reference(enthalpy, left, right, centers):
    """Evaluate the exact first-integral formula by high-precision bisection."""
    endpoints = sorted({right, left, *(t for t in (enthalpy.solidus, enthalpy.liquidus)
                                      if right < t < left)})
    segments = []
    for a, b in zip(endpoints, endpoints[1:]):
        Ha, Hb = enthalpy(a), enthalpy(b)
        segments.append((decimal(a), decimal(b), decimal(Ha), decimal((Hb - Ha) / (b - a))))

    def length(flux, bottom):
        total = Decimal(0)
        for a, b, Ha, slope in segments:
            start = max(a, bottom)
            if start < b:
                total += ((flux - Ha - slope * (start - a)) /
                          (flux - Ha - slope * (b - a))).ln() / slope
        return total

    upper_boundary = decimal(left)
    lower_boundary = decimal(right)
    low = decimal(enthalpy(left))
    high = low + decimal(left - right)
    for _ in range(130):
        candidate = (low + high) / 2
        if length(candidate, lower_boundary) > 1:
            low = candidate
        else:
            high = candidate
    flux = (low + high) / 2
    profile = []
    for center in centers:
        lo, hi = lower_boundary, upper_boundary
        for _ in range(115):
            temperature = (lo + hi) / 2
            if length(flux, temperature) > center:
                lo = temperature
            else:
                hi = temperature
        profile.append((lo + hi) / 2)
    return flux, profile


def main():
    getcontext().prec = 48
    H = Enthalpy(F(49, 100), F(51, 100), F(100))
    for step in (F(1, 32), F(1, 2), F(3)):
        for t in (F(-1), H.solidus, F(1, 2), H.liquidus, F(2)):
            assert H.inverse_diagonal(step, t + step * H(t)) == t

    def residual(t):
        return t + 3 * min(max(t, -1), 1)

    def newton(t):
        return t - residual(t)

    assert residual(0) == 0 and newton(3) == -3 and newton(-3) == 3
    print("Undamped Newton two-cycle: 3, -3, 3")

    for cells in (16, 32, 64, 128):
        (low, high), cell_bounds = finite_volume_bracket(H, cells, F(1), F(0))
        centers = [decimal(F(2 * k + 1, 2 * cells)) for k in range(cells)]
        exact_flux, exact_profile = continuum_reference(H, F(1), F(0), centers)
        midpoint = [decimal((lo + hi) / 2) for lo, hi in cell_bounds]
        width = max(hi - lo for lo, hi in cell_bounds)
        error = max(abs(x - y) for x, y in zip(midpoint, exact_profile, strict=True))
        flux_error = abs(decimal((low + high) / 2) - exact_flux)
        print(f"{cells:3} cells: continuum J={exact_flux:.10f}, flux error {flux_error:.3e}, "
              f"profile error {error:.3e}, certified discrete width <= {width_upper(width)}")

        if cells == 16:
            iterations, jacobi = jacobi_bracket(H, cells, F(1), F(0), F(1, 10 ** 7))
            assert all(jlo <= slo <= shi <= jhi for ((slo, shi), (jlo, jhi)) in
                       zip(cell_bounds, jacobi, strict=True))
            jacobi_width = max(hi - lo for lo, hi in jacobi)
            print(f"Jacobi cross-check: {iterations} sweeps, discrete width <= {width_upper(jacobi_width)}")


if __name__ == "__main__":
    main()

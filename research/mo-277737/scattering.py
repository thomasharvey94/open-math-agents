"""Outward interval shooting for a half-line csch² barrier."""

from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction

import mpmath as mp


iv = mp.iv
iv.dps = 35


def as_interval(x: Fraction):
    return iv.mpf(x.numerator) / x.denominator


def potential_and_coth(x):
    e = iv.exp(-2 * x)
    return 4 * e / (1 - e)**2, (1 + e) / (1 - e)


def origin_phase(k, a):
    """Bound the Pruefer phase of the regular solution at the positive start."""
    alpha = (1 + iv.sqrt(5)) / 2
    q = k**2 + alpha**2
    contraction = q * a**2 / 2
    if not contraction.b < 0.5:
        raise ValueError("the origin interval is too large for the Volterra bound")
    _, coth = potential_and_coth(a)
    high = alpha * coth
    low = high - q * a / (1 - 2 * contraction)
    if not low.a > 0:
        raise ValueError("the regular solution's initial logarithmic slope was not positive")
    return iv.mpf([iv.atan2(k, high).a, iv.atan2(k, low).b])


def derivatives(k, x, phase):
    v, coth = potential_and_coth(x)
    vp = -2 * v * coth
    s2 = iv.sin(phase)**2
    sine = iv.sin(2 * phase)
    f = k - v / k * s2
    fx = -vp / k * s2
    fy = -v / k * sine
    return v, coth, vp, s2, sine, f, fx, fy


def taylor_step(k, x, h, phase):
    """Enclose the exact phase flow from a single endpoint over one step."""
    _, _, _, _, _, f0, fx0, fy0 = derivatives(k, x, phase)
    g0 = fx0 + fy0 * f0
    time = iv.mpf([x.a, (x + h).b])
    tube = iv.mpf([phase.a, (phase + k * h).b])
    v, coth, vp, s2, sine, f, fx, fy = derivatives(k, time, tube)
    f = iv.mpf([max(iv.mpf(0), f.a), min(k.b, f.b)])
    vpp = 4 * v * coth**2 + 2 * v**2
    fxx = -vpp / k * s2
    fxy = -vp / k * sine
    fyy = -2 * v / k * iv.cos(2 * tube)
    third = fxx + 2 * fxy * f + fyy * f**2 + fy * (fx + fy * f)
    return phase + h * f0 + h**2 / 2 * g0 + h**3 / 6 * third


@dataclass(frozen=True)
class ShootingResult:
    initial: object
    phase_at_cutoff: object
    phase_at_infinity: object
    origin_width_bound: object
    discretization_width_bound: object
    tail_width_bound: object
    steps: int


def shoot(k: str, start: str = "0.001", stop: str = "11", max_step: str = "0.008") -> ShootingResult:
    frequency = Fraction(k)
    x, end, step_limit = map(Fraction, (start, stop, max_step))
    if frequency <= 0 or not 0 < x < end or step_limit <= 0:
        raise ValueError("frequency and step must be positive and 0 < start < stop")
    ki = as_interval(frequency)
    initial = origin_phase(ki, as_interval(x))
    phase = initial
    local_widths = iv.mpf(0)
    steps = 0
    while x < end:
        h = min(x / 16, step_limit, end - x)
        xi = as_interval(x)
        hi = as_interval(h)
        if not phase.b <= (ki * xi).a:
            raise ArithmeticError("the interval left the certified phase range; reduce the maximum step")
        lower = taylor_step(ki, xi, hi, phase.a)
        upper = taylor_step(ki, xi, hi, phase.b)
        local_widths += (lower.b - lower.a) + (upper.b - upper.a)
        phase = iv.mpf([max(iv.mpf(0), lower.a), upper.b])
        x += h
        steps += 1

    cutoff_phase = phase - ki * as_interval(end)
    decay = iv.exp(-2 * as_interval(end))
    tail = 2 * decay / ((1 - decay) * ki)
    result = iv.mpf([(cutoff_phase - tail).a, cutoff_phase.b])
    amplification = iv.exp(2 / iv.pi)
    return ShootingResult(initial, cutoff_phase, result, amplification * (initial.b - initial.a),
                          amplification * local_widths, tail, steps)


def analytic_phase(k: str):
    """Gamma phase of the exact regular generalized Pöschl–Teller solution."""
    with mp.workdps(65):
        alpha = (1 + mp.sqrt(5)) / 2
        frequency = mp.mpf(k)
        return mp.im(mp.loggamma(alpha - 1j * frequency) - mp.loggamma(1 - 1j * frequency))


def format_enclosure(enclosure, digits: int = 10) -> str:
    with mp.workdps(max(iv.dps, digits) * 2 + 10):
        scale = 10**digits
        low = int(mp.floor(mp.mpf(enclosure.a) * scale))
        high = int(mp.ceil(mp.mpf(enclosure.b) * scale))
    return f"[{Decimal(low).scaleb(-digits):.{digits}f}, {Decimal(high).scaleb(-digits):.{digits}f}]"


def main() -> None:
    from time import perf_counter

    for k in ("0.05", "0.2", "1", "5"):
        start = perf_counter()
        shot = shoot(k)
        reference = analytic_phase(k)
        print(f"k={k:>4} phase {format_enclosure(shot.phase_at_infinity)} "
              f"reference {float(reference):.10f}; "
              f"origin width {float(shot.origin_width_bound.b):.2g}, "
              f"integration width {float(shot.discretization_width_bound.b):.2g}, "
              f"tail width {float(shot.tail_width_bound.b):.2g}; {shot.steps} steps, "
              f"{perf_counter() - start:.2f}s")


if __name__ == "__main__":
    main()

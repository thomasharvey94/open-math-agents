"""Sharp clipping distortion for normal marginals and exact empirical rank bounds."""
from fractions import Fraction
from pathlib import Path
import mpmath as mp


def tail(x):
    return mp.erfc(x / mp.sqrt(2)) / 2


def density(x):
    return mp.exp(-x*x/2) / mp.sqrt(2*mp.pi)


def sharp_loss(sigma_x, sigma_y, limit_x, limit_y):
    """Maximum absolute covariance distortion over all marginal couplings."""
    sx, sy, tx, ty = map(mp.mpf, (sigma_x, sigma_y, limit_x, limit_y))
    if min(sx, sy, tx, ty) < 0 or not mp.isfinite(sx) or not mp.isfinite(sy):
        raise ValueError("finite nonnegative scales and nonnegative limits required")
    if sx == 0 or sy == 0:
        return mp.mpf(0)
    a, b = sorted((tx/sx, ty/sy))
    if mp.isinf(a):
        return mp.mpf(0)
    correction = 0 if mp.isinf(b) else a * (density(b) - b * tail(b))
    return 2 * sx * sy * (tail(a) + correction)


def threshold(fraction, steps=100):
    """Common limit in marginal standard deviations for a requested fraction of σxσy."""
    fraction = mp.mpf(fraction)
    if not 0 < fraction < 1:
        raise ValueError("fraction must be strictly between zero and one")
    lo, hi = mp.mpf(0), mp.mpf(1)
    while sharp_loss(1, 1, hi, hi) > fraction:
        hi *= 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if sharp_loss(1, 1, mid, mid) > fraction:
            lo = mid
        else:
            hi = mid
    return lo, hi


def equal_magnitude_witness(rho, limit, steps=140):
    """A feasible positive clipped covariance at specified raw standard-normal rho.

    Signs agree for small magnitudes, disagree for large ones. The extreme
    correlations use the corresponding constant sign.
    """
    rho, t = map(mp.mpf, (rho, limit))
    if not -1 <= rho <= 1 or t < 0:
        raise ValueError("invalid correlation or limit")
    clipped_second = 1 - sharp_loss(1, 1, t, t)
    if abs(rho) == 1:
        return (mp.inf if rho == 1 else mp.mpf(0)), rho * clipped_second
    def tail_energy(b):
        return 2 * (b * density(b) + tail(b))
    target = (1 - rho)/2
    lo, hi = mp.mpf(0), mp.mpf(1)
    while tail_energy(hi) > target:
        hi *= 2
    for _ in range(steps):
        mid = (lo + hi)/2
        if tail_energy(mid) > target:
            lo = mid
        else:
            hi = mid
    b = (lo + hi)/2
    if b >= t:
        tail_clipped = 2*t*t*tail(b)
    else:
        tail_clipped = tail_energy(b) - tail_energy(t) + 2*t*t*tail(t)
    return b, clipped_second - 2*tail_clipped


def clip(x, t):
    return max(-t, min(t, x))


def mean(xs):
    return sum(xs)/len(xs)


def covariance(x, y):
    return mean([a*b for a, b in zip(x, y)]) - mean(x)*mean(y)


def empirical(x, y, tx, ty):
    """Actual and sharp possible covariance losses across permutations, exactly for Fractions."""
    if not x or len(x) != len(y) or min(tx, ty) < 0:
        raise ValueError("paired nonempty columns and nonnegative clip limits required")
    mx, my = mean(x), mean(y)
    x, y = [a - mx for a in x], [a - my for a in y]
    def loss(u, v):
        return covariance(u,v) - covariance([clip(a, tx) for a in u], [clip(b, ty) for b in v])
    u, v = sorted(x), sorted(y)
    return {"raw": covariance(x,y), "actual_loss": loss(x,y),
            "minimum_loss": loss(u, v[::-1]), "maximum_loss": loss(u,v)}


def norris():
    data = Path(__file__).with_name("Norris.dat").read_text(encoding="ascii")
    pairs = data.split("Data:       y          x")[-1].strip().splitlines()
    return list(zip(*(tuple(Fraction(v) for v in line.split()) for line in pairs)))


if __name__ == "__main__":
    mp.mp.dps = 50
    for t in range(1, 5):
        print("common limit", t, "sigma, sharp fraction", mp.nstr(sharp_loss(1,1,t,t),12))
    for loss in (".10", ".05", ".01", ".001"):
        print("tolerance", loss, "limit / sigma", mp.nstr(threshold(loss)[1], 14))
    print("zero raw correlation, threshold one:", *(mp.nstr(v, 12) for v in equal_magnitude_witness(0,1)))
    y,x = norris()
    for t in (300, 400, 500):
        result = empirical(x,y,t,t)
        print("Norris", len(x), "threshold", t, {k:round(float(v),6) for k,v in result.items()})

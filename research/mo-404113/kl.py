"""Certify ideal KL ranks for the unit-interval exponential covariance using rational bounds."""

from fractions import Fraction as F
from argparse import ArgumentParser


def atan_series(x, terms=18):
    """Enclose arctan(x) by consecutive alternating partial sums for |x| <= 1/2."""
    assert abs(x) <= F(1, 2)
    term, total = x, F(0)
    for k in range(terms):
        total += term / (2*k+1)
        term *= -x*x
    other = total + term/(2*terms+1)
    return min(total, other), max(total, other)


# Machin's identity, with separate interval endpoints in the subtraction.
fifth = atan_series(F(1, 5))
small = atan_series(F(1, 239))
PI = 16*fifth[0]-4*small[1], 16*fifth[1]-4*small[0]


def atan_positive(x):
    if x > 1:
        lo, hi = atan_positive(1/x)
        return PI[0]/2-hi, PI[1]/2-lo
    if x > F(1, 2):
        lo, hi = atan_series((x-1)/(x+1))
        return PI[0]/4+lo, PI[1]/4+hi
    return atan_series(x)


def root(a, k, grid=10**10):
    """Enclose the unique positive solution of w + 2 atan(w/a) = k pi."""
    def sign(w):
        lo, hi = atan_positive(w/a)
        if w + 2*hi < k*PI[0]:
            return -1
        if w + 2*lo > k*PI[1]:
            return 1
        return 0

    lo, hi = 0, (4*k)*grid
    while hi-lo > 2:
        mid = (lo+hi)//2
        s = sign(F(mid, grid))
        if s < 0:
            lo = mid
        elif s > 0:
            hi = mid
        else:
            assert sign(F(mid-1,grid)) == -1 and sign(F(mid+1,grid)) == 1
            lo, hi = mid-1, mid+1
            break
    assert sign(F(lo, grid)) == -1 and sign(F(hi, grid)) == 1
    return F(lo, grid), F(hi, grid)


def outward(lo, hi, scale):
    return F((lo*scale).__floor__(), scale), F((hi*scale).__ceil__(), scale)


def cutoffs(a, thresholds):
    """Return minimal ranks and rigorous residuals on either side of each decision."""
    a = F(a)
    assert a > 0
    thresholds = set(thresholds)
    remaining = (F(1), F(1))
    results = {}
    k = 0
    while thresholds:
        k += 1
        lo, hi = root(a, k)
        eigen_lo, eigen_hi = outward(2*a/(a*a+hi*hi), 2*a/(a*a+lo*lo), 10**14)
        previous = remaining
        remaining = previous[0]-eigen_hi, previous[1]-eigen_lo
        for tol in sorted(thresholds):
            if remaining[1] <= tol:
                assert previous[0] > tol
                results[tol] = k, previous, remaining
                thresholds.remove(tol)
            else:
                assert remaining[0] > tol, "Increase the root or eigenvalue precision"
    return results


def display(bounds):
    # Both endpoints are rounded away from the interval to six decimal places.
    lo,hi = outward(*bounds, 10**6)
    def decimal(q):
        ticks = int(q*10**6)
        return f"{ticks//10**6}.{ticks%10**6:06d}"
    return f"[{decimal(lo)}, {decimal(hi)}]"


def midpoint_crosscheck():
    import numpy as np

    print("Midpoint matrix check, exponential range a=5, residual after 20 modes:")
    for n in (100, 200, 400):
        x = (np.arange(n)+0.5)/n
        covariance = np.exp(-5*np.abs(x[:, None]-x[None, :]))/n
        values = np.linalg.eigvalsh(covariance)
        print(f"{n} cells: {1-values[-20:].sum():.9f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--grid-check", action="store_true", help="also diagonalize midpoint grids (requires NumPy)")
    args = parser.parse_args()
    for a in (1, 5, 20):
        for threshold,(k,prev,now) in cutoffs(a, (F(1,10),F(1,20))).items():
            print(f"a={a:2d}, target {100*threshold}%: {k} modes; before {display(prev)}; after {display(now)}")
    if args.grid_check:
        midpoint_crosscheck()

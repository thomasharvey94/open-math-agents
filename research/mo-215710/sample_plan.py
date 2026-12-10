"""Exact sample-size decisions for simultaneous Gaussian correlation bounds."""

from fractions import Fraction
from math import comb


def gaussian_bound(t, recordings, planes):
    if recordings < 3 or not 0 < t < 2 or planes < 0:
        raise ValueError("need T >= 3, 0 < t < 2, and a nonnegative plane count")
    ratio = (4 - t*t) / (4 + t*t)
    return min(1, planes * ratio**(recordings - 2))


def first_recording_count(t, alpha, planes):
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie strictly between zero and one")
    lower, upper = 2, 3
    while gaussian_bound(t, upper, planes) > alpha:
        upper *= 2
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if gaussian_bound(t, mid, planes) <= alpha:
            upper = mid
        else:
            lower = mid
    return upper


def null_pair_tail_even(t, recordings):
    """Exact two-sided null Pearson tail; integrate its polynomial density."""
    if recordings < 4 or recordings % 2 or not 0 <= t <= 1:
        raise ValueError("need even T >= 4 and 0 <= t <= 1")
    degree = (recordings - 4) // 2
    def primitive(z):
        return sum(Fraction((-1)**k * comb(degree, k), 2*k+1) * z**(2*k+1)
                   for k in range(degree+1))
    return 1 - primitive(t) / primitive(Fraction(1))


def null_matrix_interval(t, recordings, channels):
    pairs = comb(channels, 2)
    if pairs == 0:
        return Fraction(0), Fraction(0)
    q = null_pair_tail_even(t, recordings)
    return (pairs*q / (1+(pairs-1)*q), min(1, pairs*q))


if __name__ == "__main__":
    t, alpha = Fraction(1, 5), Fraction(1, 20)
    for label, planes in [('arbitrary Gaussian correlation', comb(32,2)),
                          ('rank at most two', 1)]:
        required = first_recording_count(t, alpha, planes)
        previous = gaussian_bound(t, required-1, planes)
        sufficient = gaussian_bound(t, required, planes)
        assert previous > alpha >= sufficient
        print(f'{label}: T={required}, bounds {float(previous):.8f} -> {float(sufficient):.8f}')
    assert null_pair_tail_even(Fraction(1, 3), 4) == Fraction(2, 3)
    assert null_pair_tail_even(Fraction(1, 2), 6) == Fraction(5, 16)
    for T in (150, 240, 360, 400, 460):
        lower, upper = null_matrix_interval(t,T,32)
        print(f'independent channels, T={T}: [{float(lower):.8f}, {float(upper):.8f}]')

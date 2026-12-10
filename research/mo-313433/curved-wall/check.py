"""Rigorous interval arithmetic for the parabolic-wall example; standard library only."""
from fractions import Fraction as F
from math import factorial, isqrt


def atan_inverse_bounds(q):
    last = 27
    lower = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(last+1))
    return lower, lower + F(1, (2*last+3)*q**(2*last+3))


def pi_bounds():
    lo5, hi5 = atan_inverse_bounds(5)
    lo239, hi239 = atan_inverse_bounds(239)
    return 16*lo5-4*hi239, 16*hi5-4*lo239


def sqrt_bounds(q):
    scale = 10**24
    n = isqrt(q.numerator * scale**2 // q.denominator)
    return F(n, scale), F(n+1, scale)


def exp_bounds(q):
    assert abs(q) < 1
    if q < 0:
        lo, hi = exp_bounds(-q)
        return 1/hi, 1/lo
    last = 14
    lo = sum(q**k/factorial(k) for k in range(last+1))
    first_omitted = q**(last+1)/factorial(last+1)
    return lo, lo + first_omitted/(1-q/(last+2))


def enclose(kappa):
    # c(t)=t(t-1), T=1, y=3/20 and 1/10 <= z <= 1/5.
    y, zmax = F(3,20), F(1,5)
    s2 = 2*kappa
    pi_lo, pi_hi = pi_bounds()
    corr_lo = sqrt_bounds(pi_lo/kappa)[0]/2
    corr_hi = sqrt_bounds(pi_hi/kappa)[1]/2
    # On an excursion, I=2 * integral R_s ds. E[I^2] <= 3*(pi/4)^2.
    second = 3*pi_hi**2/(32*s2)
    ratio_lo = exp_bounds(-F(1,6*s2))[0]*(1-corr_hi)
    ratio_hi = exp_bounds((2*(zmax+y)-F(1,6))/s2)[1]*(1-corr_lo+second)
    flat_lo = exp_bounds(-(y*y+zmax*zmax)/(4*kappa))[0]
    return ratio_lo, ratio_hi, flat_lo


def outward(lo, hi, units=10**6):
    assert 0 < lo <= hi
    return (lo*units).__floor__(), (hi*units).__ceil__()


def main():
    for value in (100,400):
        lo, hi, _ = enclose(value)
        print(f'kappa={value}, curved / stationary, ppm:', outward(lo,hi))
    l1,h1,f1 = enclose(100)
    l2,h2,f2 = enclose(400)
    # Normalized curved solution / flat leading coefficient belongs to [l*f,h].
    lo,hi = l1*f1/h2,h1/(l2*f2)
    print('curved u100 / u400, ppm:',outward(8*lo,8*hi))
    print('ratio divided by the leading prediction 8, ppm:',outward(lo,hi))
    assert h1 < F(92,100)
    assert hi < F(97,100)


if __name__ == '__main__':
    main()

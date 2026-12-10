"""Certified worst-case reading budgets for unit-gain Gaussian measurements.

All numerical enclosures use outward-rounded integers and fractions. Run with
Python 3.10 or newer. No third-party packages or external files are needed.
"""
from fractions import Fraction as F
from math import ceil, floor


SCALE = 10**28


def mul(x, y):
    return x[0]*y[0]//SCALE, (x[1]*y[1] + SCALE-1)//SCALE


def exp_minus(x):
    """Alternating Taylor bounds at a reduced argument, then exact squaring."""
    assert x >= 0
    reductions = 0
    while x > 1:
        x /= 2
        reductions += 1
    term = total = F(1)
    for j in range(1, 25):
        term *= -x/j
        total += term
    out = floor(SCALE*(total-term*x/25)), ceil(SCALE*total)
    for _ in range(reductions):
        out = mul(out, out)
    return out


def pi_bounds():
    def atan(q):
        x = sum((F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(20)), F(0))
        return x, x + F(1, 41*q**41)
    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def sech_from_decay(u):
    """sech(x) = 2u/(1+u²) increases with u = exp(-x) in [0,1]."""
    a, b = u
    assert 0 <= a <= b <= SCALE
    return (2*SCALE*SCALE*a//(SCALE*SCALE+a*a),
            -((-2*SCALE*SCALE*b)//(SCALE*SCALE+b*b)))


def binary_risk(s, steps_per_unit=256, stop=20):
    """Enclose the Bayes mean squared error for a uniform binary input."""
    assert s >= 0 and steps_per_unit > 0 and stop > 0
    count = steps_per_unit*stop
    assert count % 2 == 0
    h = F(1, steps_per_unit)
    pi_lo, pi_hi = pi_bounds()
    gaussian = exp_minus(s/2)
    ratio = exp_minus(s*h*h/2)
    ratio_step = exp_minus(s*h*h)
    decay = (SCALE, SCALE)
    decay_step = exp_minus(pi_hi*h/2)[0], exp_minus(pi_lo*h/2)[1]
    total_lo = total_hi = 0
    for j in range(count+1):
        weight = 1 if j in (0,count) else 4 if j%2 else 2
        fl, fu = mul(gaussian, sech_from_decay(decay))
        total_lo += weight*fl
        total_hi += weight*fu
        gaussian = mul(gaussian, ratio)
        ratio = mul(ratio, ratio_step)
        decay = mul(decay, decay_step)
    a = pi_hi / 2
    derivative = 3*s*s + 6*s*a*a + 5*a**4
    error = stop*h**4*derivative/180
    tail = F(4,3)*exp_minus(F(3*stop,2))[1]/SCALE
    return (max(F(0), total_lo*h/(3*SCALE)-error),
            min(F(1), total_hi*h/(3*SCALE)+error+tail))


def outward(x, upper=False):
    value = (ceil if upper else floor)(10**8*x)
    return f"{value//10**8}.{value%10**8:08d}"


if __name__ == "__main__":
    for n, m in [(8,15),(8,16),(4,7),(4,8),(3,5),(3,6)]:
        s = F(m, n*n)
        lo, hi = binary_risk(s)
        assert 0 < hi-lo < F(1,10**7)
        linear = 1/(1+s)
        print(f"{n} coefficients, {m} readings: binary lower certificate in "
              f"[{outward(lo)}, {outward(hi,True)}], tight-frame upper risk {linear}")
    for n in range(1,9):
        target = F(n, n+2)
        lo, _ = binary_risk(F(2*n-1,n*n))
        assert lo > target
        print(f"Exact minimum {2*n} readings for n={n} and risk at most {target}.")

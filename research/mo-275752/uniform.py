"""Exact risk enclosure for a survey with uniform independent response rates."""
from fractions import Fraction as F
from math import comb, isqrt


def risk_and_slope(n, w, rho):
    risk = slope = 0
    for k in range(n+1):
        h = n-k
        weight = comb(n,k)*w**k*(1-w)**h
        value = k + k*(k-1)*rho
        derivative = k*(k-1)
        if h and k:
            denom = 1+(h-1)*rho
            value -= k*k*h*rho**2/denom
            derivative -= k*k*h*rho*(2+(h-1)*rho)/denom**2
        risk += weight*value
        slope += weight*derivative
    return risk, slope


def enclose(n, w, steps=42):
    assert n >= 2 and 0 < w < 1
    lo, hi = F(0), F(1)
    if risk_and_slope(n,w,hi)[1] >= 0:
        r, _ = risk_and_slope(n,w,hi)
        return hi, hi, r, r
    assert risk_and_slope(n,w,lo)[1] >= 0
    for _ in range(steps):
        mid = (lo+hi)/2
        if risk_and_slope(n,w,mid)[1] >= 0:
            lo = mid
        else:
            hi = mid
    r1, d1 = risk_and_slope(n,w,lo)
    r2, d2 = risk_and_slope(n,w,hi)
    # A concave function lies below both endpoint tangents.
    return lo, hi, max(r1,r2), min(r1+d1*(hi-lo),r2-d2*(hi-lo))


if __name__ == "__main__":
    lo, hi, lower, upper = enclose(100, F(7,10))
    digits = 10**9
    assert lower <= upper
    print("Maximizing common correlation lies between:", float(lo), float(hi))
    print("Risk enclosure, denominator", digits, ":",
          (lower*digits).__floor__(), (upper*digits).__ceil__())
    # For a uniform fixed-size sample the minimax predictor has a single weight.
    n, k, h = 100, 70, 30
    radicand = k*h*(n-1)
    root_lo = F(isqrt(radicand*digits**2), digits)
    root_hi = root_lo + F(1,digits)
    c_low = (k*h-root_hi)/(h*(h-1))
    c_high = (k*h-root_lo)/(h*(h-1))
    assert 0 < c_low < c_high
    print("Fixed 30 responses, risk bounds with same denominator:",
          ((k+h*c_low**2)*digits).__floor__(), ((k+h*c_high**2)*digits).__ceil__())

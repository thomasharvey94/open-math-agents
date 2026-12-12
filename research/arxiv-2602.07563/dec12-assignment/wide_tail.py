"""A rational, monotone upper bound for the nonconstant coefficient mass.
See quadratic.md. The bound depends on k and a lower bound on the larger dimension.
"""
from fractions import Fraction as Q
from math import comb


def envelope(k, lower):
    if not 1 <= k < lower:
        raise ValueError("Need a lower dimension bound strictly greater than k")
    v=[Q(1)]
    for i in range(1,k+1):
        row=[]
        for r in range(i):
            accum=v[r]
            for h in range(r):
                d=r-h
                accum += v[h] * Q(comb(i-1-h,d)*(d-1)**(d-1), (lower-i+1)**d)
            row.append(Q(2*i,2*i-r)*accum)
        v=row+[Q(0)]
    return sum(v[1:])


def cutoff(k):
    lo,hi=k,4*k*k
    while hi-lo>1:
        mid=(lo+hi)//2
        if envelope(k,mid)<1:
            hi=mid
        else:
            lo=mid
    if envelope(k,hi)>=1:
        raise ArithmeticError("No verified envelope bound")
    return hi


if __name__=="__main__":
    for k in range(2,19):
        m=cutoff(k)
        print(k,m,(m-k)*(m-k+1)//2, f"{float(envelope(k,m)):.7f}")

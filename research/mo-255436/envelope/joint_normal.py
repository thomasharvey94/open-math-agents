"""Rigorous clipped-covariance intervals under a joint Gaussian model."""
from math import factorial
from intervals import Bound, ZERO, ONE, SCALE, density_cdf
from transport import rational


def power(x,n):
    result=ONE
    while n:
        if n%2: result=result*x
        x=x*x
        n//=2
    return result


def hermite_moments(t,degree):
    density,prob=density_cdf(t)
    second=prob-t*density+t*t*(ONE-prob)
    moments={1:prob}
    previous,current=ONE,t
    for j in range(1,degree-1):
        if j%2:
            moments[j+2]=-(density*current)
        previous,current=current,t*current-previous.times(j)
    return second,moments


def joint_covariance(rho,a,b,degree=31):
    """Bounds use a Hermite expansion and the remaining L² coefficient energy."""
    if not -SCALE<=rho.lo<=rho.hi<=SCALE or min(a.lo,b.lo)<0:
        raise ValueError("invalid correlation or clipping threshold")
    if degree<1 or degree%2==0:
        raise ValueError("use a positive odd truncation degree")
    if rho in (-ONE,ONE):
        small,large=(a,b) if a.lo<=b.lo else (b,a)
        _,fs=density_cdf(small)
        d,fl=density_cdf(large)
        return rho*(fs-small*(d-large*(ONE-fl)))
    va,aa=hermite_moments(a,degree)
    vb,bb=hermite_moments(b,degree)
    total=ZERO
    for k in range(1,degree+1,2):
        denominator=factorial(k)
        total+=(aa[k]*bb[k]).over(denominator)*power(rho,k)
        va-=(aa[k]*aa[k]).over(denominator)
        vb-=(bb[k]*bb[k]).over(denominator)
    remainder=power(Bound(0,max(abs(rho.lo),abs(rho.hi))),degree+2)*va.sqrt()*vb.sqrt()
    return total+Bound(-remainder.hi,remainder.hi)


if __name__=="__main__":
    for r in ("0","1/2","9/10","-1/2"):
        print(r,joint_covariance(rational(r),ONE,ONE,63).decimals(12))

"""Bracket the cutoff where omitting the imaginary part exceeds a relative tolerance."""
from fractions import Fraction
from flint import ctx
from moments import ball, compute


def threshold(m,ell,epsilon,tolerance,steps=50):
    tolerance=Fraction(tolerance)
    if tolerance<=0 or steps<0:
        raise ValueError("positive tolerance and nonnegative bisection count required")
    def above(alpha):
        for bits in (64,128,256,512,1024):
            v=compute(m,ell,epsilon,alpha,bits=bits)
            with ctx.workprec(2*bits):
                excess=abs(v.imag_upper)-ball(tolerance)*v.real
                if excess>0:
                    return True
                if excess<0:
                    return False
        raise ArithmeticError("branch comparison unresolved at a candidate midpoint")
    lower,upper=Fraction(1),Fraction(2)
    while not above(upper):
        lower,upper=upper,2*upper
    for _ in range(steps):
        mid=(upper+lower)/2
        if above(mid):
            upper=mid
        else:
            lower=mid
    return lower,upper


if __name__=="__main__":
    for m,ell in ((0,0),(2,1),(8,4)):
        for epsilon in ("1/10","1","10"):
            lo,hi=threshold(m,ell,epsilon,"1/100")
            print(m,ell,epsilon,"1% crossing alpha",round(float((lo+hi)/2),10),
                  "bracket width",float(hi-lo),"exact endpoints",lo,hi)

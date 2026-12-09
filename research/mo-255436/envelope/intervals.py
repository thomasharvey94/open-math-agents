"""Outward-rounded fixed-point intervals for half-normal bin integrals."""
from dataclasses import dataclass
from functools import cache
from math import isqrt


SCALE = 10**40


def ceildiv(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Bound:
    lo: int
    hi: int

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("empty interval")

    @classmethod
    def fraction(cls, p, q=1):
        if q <= 0:
            raise ValueError("positive denominator required")
        return cls(p*SCALE//q, ceildiv(p*SCALE,q))

    def __neg__(self):
        return Bound(-self.hi,-self.lo)

    def __add__(self, other):
        return Bound(self.lo+other.lo,self.hi+other.hi)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = [a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Bound(min(products)//SCALE, ceildiv(max(products),SCALE))

    def times(self, p):
        return Bound(min(p*self.lo,p*self.hi),max(p*self.lo,p*self.hi))

    def over(self, q):
        if q <= 0:
            raise ValueError("positive denominator required")
        return Bound(self.lo//q,ceildiv(self.hi,q))

    def quotient(self, other):
        if other.lo <= 0:
            raise ValueError("positive denominator interval required")
        reciprocal = Bound(SCALE*SCALE//other.hi,ceildiv(SCALE*SCALE,other.lo))
        return self * reciprocal

    def sqrt(self):
        if self.hi < 0:
            raise ValueError("negative square root")
        lo = isqrt(max(0,self.lo)*SCALE)
        hi = isqrt(self.hi*SCALE)
        return Bound(lo,hi+int(hi*hi < self.hi*SCALE))

    def decimals(self, places=8):
        factor = 10**places
        def render(k):
            magnitude = abs(k)
            return ("-" if k < 0 else "") + f"{magnitude//factor}.{magnitude%factor:0{places}d}"
        return [render(self.lo*factor//SCALE),render(ceildiv(self.hi*factor,SCALE))]


ZERO, ONE = Bound.fraction(0), Bound.fraction(1)


def arctan_inverse(q):
    total = ZERO
    for k in range(100):
        term = Bound.fraction(1,(2*k+1)*q**(2*k+1))
        following = total + (term if k%2 == 0 else -term)
        if term.hi <= 2:
            return Bound(min(total.lo,following.lo),max(total.hi,following.hi))
        total = following
    raise ArithmeticError("arctangent enclosure did not converge")


# Machin's formula and the alternating arctangent series enclose π.
PI = arctan_inverse(5).times(16) - arctan_inverse(239).times(4)
HALF_NORMAL_FACTOR = Bound.fraction(2).quotient(PI).sqrt()


@cache
def density_cdf(z):
    """Return intervals for d(z) and F(z), z nonnegative; d is half-normal."""
    if z.lo < 0 or z.hi > 10*SCALE:
        raise ValueError("verified series supports 0 <= z <= 10")
    v = (z*z).over(2)
    power = ONE
    exp_sum = ZERO
    int_sum = ZERO
    for k in range(400):
        signed = power if k%2 == 0 else -power
        exp_sum = exp_sum + signed
        int_sum = int_sum + signed.over(2*k+1)
        # Alternating remainders are bounded once the remaining terms decrease.
        power = (power*v).over(k+1)
        if (k+2)*SCALE > v.hi and power.hi <= 10**7:
            error = Bound(-power.hi,power.hi)
            return HALF_NORMAL_FACTOR*(exp_sum+error), HALF_NORMAL_FACTOR*z*(int_sum+error)
    raise ArithmeticError("series did not reach requested precision")

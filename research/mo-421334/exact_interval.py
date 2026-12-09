"""Exact fixed-point outward interval arithmetic for the prolate certificates."""

from dataclasses import dataclass


DIGITS = 220
UNIT = 10**DIGITS


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def integer(value):
        return Interval(value * UNIT, value * UNIT)

    @staticmethod
    def rational(numerator, denominator):
        return Interval(numerator * UNIT // denominator, -(-numerator * UNIT // denominator))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        products = (
            self.lo * other.lo, self.lo * other.hi,
            self.hi * other.lo, self.hi * other.hi,
        )
        return Interval(min(products) // UNIT, -(-max(products) // UNIT))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("interval divisor contains zero")
        quotients = [(x * UNIT, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(a // b for a, b in quotients), max(-(-a // b) for a, b in quotients))

    def abs_upper(self):
        return max(abs(self.lo), abs(self.hi))

    def square(self):
        left, right = self.lo**2, self.hi**2
        low = 0 if self.lo <= 0 <= self.hi else min(left, right)
        return Interval(low // UNIT, -(-max(left, right) // UNIT))


def atan_inv(denominator):
    """Alternating-series enclosure for arctan(1/denominator)."""
    result = Interval.integer(0)
    power = denominator
    index = 0
    while True:
        term = Interval.rational(1, (2*index + 1) * power)
        if term.hi <= 1:
            return result + Interval(-1, 1)
        result = result + (term if index % 2 == 0 else -term)
        power *= denominator**2
        index += 1


def set_precision(digits):
    global DIGITS, UNIT
    DIGITS = digits
    UNIT = 10**digits
    return Interval.integer(16) * atan_inv(5) - Interval.integer(4) * atan_inv(239)


def sin_nonnegative(x):
    """Enclose sin on [0, pi] by a Taylor sum and its next-term bound."""
    assert 0 <= x.lo <= x.hi <= 4*UNIT
    total = x
    term = x
    x_squared = x.square()
    index = 1
    while True:
        term = term * x_squared / Interval.integer((2*index)*(2*index+1))
        # From index three onward, all remaining terms decrease for x ≤ 4.
        if index >= 3 and term.hi <= 3:
            return total + Interval(-term.hi, term.hi)
        total = total + (term if index % 2 == 0 else -term)
        index += 1

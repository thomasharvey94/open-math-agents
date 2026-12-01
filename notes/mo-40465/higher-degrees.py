"""Verify macro-word counts and minimal polynomial degrees in small cases."""
from itertools import product
from math import comb
from sympy import Poly, Rational, Symbol, together

Y = Symbol("Y")
F = Symbol("F")


def check(m):
    width = 2 * (m-1)
    pos = (1,) * m + (-1,) * (m-2)
    neg = (-1,) * width
    for length in range(1, 14):
        count = 0
        for word in product((0, 1), repeat=length):
            increments = [s for a in word for s in (pos if a else neg)]
            count += (sum(increments) == 0)
        target = comb(length, length//m) if length % m == 0 else 0
        assert count == target
    x = Rational(1, 3)
    t = x**width
    q = 1/t
    poly = Poly(Y**m - q * Y**(m-1) + 1, Y)
    assert poly.is_irreducible
    b = 1 + x*F
    y = (1+(m-1)*b)/(m*t*b)
    transformed = Poly(together(poly.as_expr().subs(Y,y)).as_numer_denom()[0], F)
    _, primitive = transformed.clear_denoms(convert=True)[1].primitive()
    assert primitive.degree() == m and primitive.is_irreducible
    return primitive


if __name__ == "__main__":
    for m in range(2, 9):
        p = check(m)
        print("degree",m,p.as_expr() if m <= 3 else "verified")


"""Exact conditional density at the top-right target for a 2-by-2 grid."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, comb

orders = tuple(permutations(range(4)))
label=3


def targets(px, py):
    rx,ty=set(px[2:]),set(py[2:])
    if len(rx & ty)==1:
        found = label in rx & ty
        return (found,found)
    sx=rx.symmetric_difference(px[1:3])
    sy=ty.symmetric_difference(py[1:3])
    return (label in sx & ty, label in rx & sy)


def count_orders():
    counts={}
    for px in orders:
        for py in orders:
            key=(px.index(label)+1,py.index(label)+1)
            cx,cy=targets(px,py)
            a,b=counts.get(key,(0,0))
            counts[key]=(a+cx,b+cy)
    return counts


def order_weight(x, r):
    return x**(r-1)*(1-x)**(4-r)/(factorial(r-1)*factorial(4-r))


def middle_gap(x,r):
    return (1-x if r<=2 else x, 3 if r in (1,4) else 2)


def x_cheaper(a, d, b, e):
    z=min(a,b)
    return sum(Q(d * (-1)**(i+j) * comb(d-1,i)*comb(e,j), i+j+1)
               * z**(i+j+1)/(a**(i+1)*b**j)
               for i in range(d) for j in range(e+1))


counts=count_orders()


def density(x,y):
    value=0
    for (r,s),(cx,cy) in counts.items():
        term = cy
        if cx != cy:
            term += (cx-cy)*x_cheaper(*middle_gap(x,r),*middle_gap(y,s))
        value += order_weight(x,r)*order_weight(y,s)*term
    return 4*value


if __name__ == "__main__":
    for point in [(Q(1,4),Q(1,4)),(Q(1,4),Q(1,2)),(Q(1,4),Q(3,4)),
                  (Q(1,2),Q(1,2)),(Q(3,4),Q(3,4))]:
        print(point,density(*point))
    assert density(Q(1,4),Q(1,4))==Q(133,1280)


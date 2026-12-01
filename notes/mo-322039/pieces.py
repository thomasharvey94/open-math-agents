"""Derive both polynomial pieces after interchanging coordinates so x <= y."""
from importlib import import_module
from sympy import symbols, Rational, expand, factor, symmetrize, integrate
from math import comb
e=import_module("exact-four")
x,y = symbols("x y")


def polynomial(point):
    total=0
    for (r,s),(cx,cy) in e.counts.items():
        v=cy
        if cx != cy:
            a,d=e.middle_gap(x,r)
            b,t=e.middle_gap(y,s)
            z=a if a.subs(point)<=b.subs(point) else b
            for i in range(d):
                for j in range(t+1):
                    alpha=Rational(d*(-1)**(i+j)*comb(d-1,i)*comb(t,j),i+j+1)
                    v+=(cx-cy)*alpha*z**(i+j+1)/(a**(i+1)*b**j)
        total+=4*e.order_weight(x,r)*e.order_weight(y,s)*v
    return expand(total.cancel())


low=polynomial({x:Rational(1,5),y:Rational(2,5)})
high=polynomial({x:Rational(2,5),y:Rational(4,5)})
print("lower:",factor(low))
print("upper minus lower:", factor(high-low))
print("symmetry obstruction:",factor(low-low.subs({x:y,y:x},simultaneous=True)))
sym=(low+low.subs({x:y,y:x},simultaneous=True))/2
print("symmetric base:",symmetrize(5*sym,x,y,formal=True))
half=Rational(1,2)
total_mass=2*(integrate(low,(y,x,1-x),(x,0,half))+
              integrate(high,(y,1-x,1),(x,0,half))+
              integrate(high,(y,x,1),(x,half,1)))
assert total_mass == 1
print("mass",total_mass)


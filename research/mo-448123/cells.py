"""Exact covariance comparison and Gaussian probabilities for three diffusion cells."""
from fractions import Fraction as F
from math import erfc, sqrt


def matrix(n, f):
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))


def edge_gram(mobility):
    incidence = ((-1,0),(1,-1),(0,1))
    return matrix(3, lambda i,j: sum(2*mu*incidence[i][k]*incidence[j][k]
                                     for k,mu in enumerate(mobility)))


def verify():
    roots = (1,2,3)
    density = tuple(r*r for r in roots)
    base = edge_gram((1,1))
    one_sided = matrix(3, lambda i,j:density[i]*base[i][j])
    cell = matrix(3, lambda i,j:roots[i]*base[i][j]*roots[j])
    edge = edge_gram(tuple(F(a+b,2) for a,b in zip(density,density[1:])))
    assert one_sided[0][1] != one_sided[1][0]
    assert cell == ((2,-4,0),(-4,16,-12),(0,-12,18))
    assert edge == ((5,-5,0),(-5,18,-13),(0,-13,13))
    assert 4 == sum(map(sum,cell)) == 2*sum((a-b)**2 for a,b in zip(roots,roots[1:]))
    assert all(sum(row)==0 for row in edge)
    print("Total mass variance per unit time, cell amplitude vs face flux:",
          sum(map(sum,cell)),sum(map(sum,edge)))
    x,q,a = F(1,100), F(2), F(0)
    for h in (F(1,200), F(1,1250)):
        t = 2*sqrt(x/(h*q))
        k = sqrt(1-4*a/q)
        p = (erfc((t-k)/sqrt(2))-erfc((t+k)/sqrt(2)))/2
        print("h =",float(h),"negative-step probability =",p)


if __name__ == "__main__":
    verify()

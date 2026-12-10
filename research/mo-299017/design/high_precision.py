"""Exact high-precision reading bounds using smooth priors on the unit ball."""
from fractions import Fraction as F
from math import ceil, prod, factorial


def beta(x, integer):
    return F(factorial(integer-1),1) / prod(x+i for i in range(integer))


def solve(matrix, rhs):
    """The Rayleigh energy matrix is positive definite, so pivots are positive."""
    rows = [list(row) + [b] for row, b in zip(matrix,rhs)]
    for k in range(len(rows)):
        pivot = rows[k][k]
        assert pivot > 0
        rows[k] = [v/pivot for v in rows[k]]
        for j in range(len(rows)):
            if j != k:
                a = rows[j][k]
                rows[j] = [v-a*w for v,w in zip(rows[j],rows[k])]
    return [row[-1] for row in rows]


def information(n, order=6):
    """Return Fisher information of a concrete polynomial-squared prior."""
    nu = F(n,2)
    basis = range(1,order+1)
    mass = [[beta(nu, i+j+1) for j in basis] for i in basis]
    energy = [[16*i*j*beta(nu+1,i+j-1) for j in basis] for i in basis]
    v = [1] + [0]*(order-1)
    def apply(a,x):
        return [sum(t*y for t,y in zip(row,x)) for row in a]
    for _ in range(12):
        w = solve(energy,apply(mass,v))
        scale = max(map(abs,w))
        v = [round(10**10*y/scale) for y in w]
    def form(matrix):
        return sum(x*y for x,y in zip(v,apply(matrix,v)))
    assert form(mass)>0 and form(energy)>0
    return form(energy)/form(mass)


if __name__ == "__main__":
    for n in (4,8,16,32,64):
        tau = F(1,100)
        prior = information(n)
        necessary = ceil(n*n/tau-prior)
        # Using a multiple of n allows explicit repeated coordinate readings.
        sufficient = n*ceil(n*(1/tau-1))
        assert 0 < necessary <= sufficient
        print(f"{n} coefficients, squared-risk target {tau}: "
              f"at least {necessary} readings, {sufficient} suffice.")

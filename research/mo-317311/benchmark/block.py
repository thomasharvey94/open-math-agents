"""Exact endpoint solve and residual checks for the MO 317311 block matrix."""

from fractions import Fraction as Q
from math import ceil, floor
from random import Random

import numpy as np


def endpoints(fa, fb, n):
    """fa and fb are the forcing on the left/right endpoints of each bond."""
    count = len(fa)
    if count != len(fb) or n < 1:
        raise ValueError("endpoint vectors must match and N must be positive")
    beta = Q(n, n + 1)
    prefix = [Q(0)]
    for left, right in zip(fa, fb):
        prefix.append(prefix[-1] + (n + 1) * (left + right))
    d_initial = (sum(fa) - beta * sum(prefix[:-1]) - prefix[-1]) / (1 + beta * count)
    a, b = [], []
    prev = Q(0)
    for left, increment in zip(fa, prefix):
        delta = d_initial + increment
        b.append(prev - delta)
        prev += left - beta * delta
        a.append(prev)
    return a, b


def entry_value(force, p, n, block, offset, a, b):
    west = a[block - 1] if block > 0 else Q(0)
    east = b[block] if block + 1 < p else Q(0)
    return force(block, offset) + ((offset + 1) * east + (n - offset) * west) / (n + 1)


def maximum_response(p,n):
    if min(p,n) < 1:
        raise ValueError("P and N must be positive")
    if p == 1:
        return 1
    vertex = Q(n*p+1,2*n)
    js = [min(p-1,max(1,v)) for v in (floor(vertex),ceil(vertex))]
    return max(j*(1+n*(p-j)) for j in js)


def dense_matrix(p,n):
    matrix = np.zeros((p*n,p*n))
    for block in range(p):
        for offset in range(n):
            i = block*n+offset
            if block > 0:
                matrix[i,block*n-1] = (n-offset)/(n+1)
            if block+1 < p:
                matrix[i,(block+1)*n] = (offset+1)/(n+1)
    return matrix


def dense_check(p,n):
    rng = Random(317311+p*n)
    rhs = [[Q(rng.randint(-100,100),17) for _ in range(n)] for _ in range(p)]
    fa = [rhs[j][-1] for j in range(p-1)]
    fb = [rhs[j+1][0] for j in range(p-1)]
    ab = endpoints(fa,fb,n)
    values = [entry_value(lambda i,j: rhs[i][j],p,n,i,j,*ab)
              for i in range(p) for j in range(n)]
    f = np.array(rhs,dtype=float).ravel()
    matrix = dense_matrix(p,n)
    direct = np.linalg.solve(np.eye(len(f))-matrix,f)
    values_float = np.asarray(values, dtype=float)
    np.testing.assert_allclose(values_float, direct, atol=2e-10, rtol=1e-12)
    eig = max(abs(np.linalg.eigvals(matrix)))
    worst = maximum_response(p,n)
    dense_response = np.linalg.solve(np.eye(len(f)) - matrix, np.ones(len(f)))
    np.testing.assert_allclose(max(dense_response), worst, atol=2e-10, rtol=1e-12)
    assert eig <= 1-1/worst+1e-12
    print(f"P={p:2d} N={n:2d}  rho={eig:.8f}  certified upper={1-1/worst:.8f}  "
          f"exact W={worst:5d}  direct-solve discrepancy={max(abs(values_float-direct)):.3g}")


def sparse_check(p,n):
    a,b = endpoints([Q(1)]*(p-1),[Q(1)]*(p-1),n)
    worst = maximum_response(p,n)
    assert max(a+b,default=Q(1)) == worst
    assert a == [j*(1+n*(p-j)) for j in range(1,p)]
    assert b == list(reversed(a))
    peak = Q(0)
    zero = Q(0)
    for block in range(p):
        # The numerator is affine in offset. Check both endpoints with one
        # common denominator; the equal affine residual then holds throughout.
        west = a[block-1] if block > 0 else zero
        east = b[block] if block+1 < p else zero
        for offset in {0,n-1}:
            v = 1+((offset+1)*east+(n-offset)*west)/(n+1)
            if block < p-1 and offset == n-1:
                assert v == a[block]
            if block > 0 and offset == 0:
                assert v == b[block-1]
            peak = max(peak,v)
    assert peak == worst
    tolerance = Q(1,100)
    passing, failing = Q(9,10**11),Q(5,10**10)
    assert worst*passing < tolerance < worst*failing
    print(f"{p*n:,} original rows, {2*(p-1)} endpoint unknowns, exact W={worst:,}")
    print(f"0.01-unit error tolerance requires residual <= {float(tolerance/worst):.10g} units")
    print(f"A residual of {float(passing):.3g} certifies {float(passing*worst):.9f}; "
          f"a residual of {float(failing):.3g} can give {float(failing*worst):.9f}.")


if __name__ == "__main__":
    for p,n in ((1,1),(1,7),(2,1),(4,1),(5,10),(10,5),(10,15)):
        dense_check(p,n)
    sparse_check(200,10000)

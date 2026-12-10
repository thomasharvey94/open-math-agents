"""Midpoint sine energy and an independent finite-difference heat replay."""

from collections import defaultdict
from fractions import Fraction

import numpy as np
from scipy.fft import dstn, idstn
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import expm_multiply


def midpoint(m):
    return (np.arange(m) + 0.5) / m


def mode_grid(n):
    v = np.arange(1, n+1, dtype=float)
    return v[:, None], v[None, :]


def energy(c, i, j):
    return float(np.sum(c*c*j**2*(i+j)**3))


def raw_coefficients(orthogonal):
    n = len(orthogonal)
    scale = np.full(n, np.sqrt(2/n))
    scale[-1] = 1/np.sqrt(n)
    return orthogonal*scale[:, None]*scale[None, :]


def squared_symbol(n):
    i = np.arange(1, n+1)
    return 4*n*n*np.sin(np.pi*i/(2*n))**2


def evolve_dst(initial, time):
    a = dstn(initial, type=2, norm="ortho")
    v = squared_symbol(len(initial))
    ax = np.exp(-time*v)
    return idstn(a*ax[:, None]*ax[None, :], type=2, norm="ortho")


def evolve_grid(initial, time):
    n = len(initial)
    diagonal = np.full(n, -2.)
    diagonal[0] -= 1
    diagonal[-1] -= 1
    line = diags([np.ones(n-1), diagonal, np.ones(n-1)], [-1, 0, 1], format="csr")*n*n
    laplace = kron(line, eye(n), format="csr") + kron(eye(n), line, format="csr")
    return expm_multiply(time*laplace, initial.ravel()).reshape((n,n))


def profile(n):
    x = midpoint(n)
    first = np.sin(np.pi*x)
    good = np.outer(first, first + np.sin(3*np.pi*x)/4)
    incompatible = np.outer(first, x*(1-x))
    return good, incompatible


def fold(n, index):
    multiple, residue = divmod(index, 2*n)
    if residue == 0:
        return 0, 0
    return min(residue, 2*n-residue), (-1)**multiple


def check_alias():
    n = 23
    rng = np.random.default_rng(250904)
    indices = rng.integers(1, 7*n+1, size=(100,2))
    c = rng.uniform(-1, 1, size=len(indices))
    x = midpoint(n)
    exact = np.zeros((n,n))
    samples = np.zeros_like(exact)
    for (i,j), a in zip(indices,c):
        samples += a*np.outer(np.sin(np.pi*i*x), np.sin(np.pi*j*x))
        p, s = fold(n, i)
        q, t = fold(n, j)
        if p and q:
            exact[p-1,q-1] += a*s*t
    actual = raw_coefficients(dstn(samples, type=2, norm="ortho"))
    np.testing.assert_allclose(exact, actual, atol=1e-12, rtol=0)

    rational = {tuple(map(int, ij)): Fraction(round(a*1000), 1000)
                for ij, a in zip(indices, c)}
    folded = defaultdict(Fraction)
    for (i,j), value in rational.items():
        p, s = fold(n, i)
        q, t = fold(n, j)
        if p and q:
            folded[p,q] += value*s*t

    def weighted_sum(arr):
        return sum(j**4*(i*i+j*j)**3*a*a for (i,j),a in arr.items())

    assert weighted_sum(folded) <= 25*weighted_sum(rational)


def report():
    check_alias()
    time = 0.003
    cap = 10000
    print("N     compatible  incompatible    after diffusion    literal symbol (compatible)")
    energies = []
    for n in (16,32,64,128,256):
        good, bad = profile(n)
        g = raw_coefficients(dstn(good, type=2, norm="ortho"))
        a = raw_coefficients(dstn(bad, type=2, norm="ortho"))
        i,j = mode_grid(n)
        smooth = a*np.exp(-time*(squared_symbol(n)[:,None]+squared_symbol(n)[None,:]))
        linear = 2*n*n*np.sin(np.pi*np.arange(1,n+1)/(2*n))/np.pi**2
        first = energy(g,i*i,j*j)
        second = energy(a,i*i,j*j)
        third = energy(smooth,i*i,j*j)
        fourth = energy(g,linear[:,None],linear[None,:])
        energies.append((first,second,third,fourth))
        print(f"{n:3d} {first:14.4f} {second:15.4g} {third:20.6f} {fourth:25.5g}")
        assert abs(first-5070.5) < 1e-5
        assert second > cap and third < cap
    for n in (1,8,25):
        _, bad = profile(n)
        direct = evolve_grid(bad,time)
        transformed = evolve_dst(bad,time)
        print(f"independent expm heat check N={n}, max error={np.max(abs(direct-transformed)):.3g}")
        np.testing.assert_allclose(direct,transformed,atol=1e-12,rtol=0)
    weights_ratio = energies[-1][1]/energies[-2][1]
    print(f"last doubling multiplies incompatible energy by {weights_ratio:.4f}")


if __name__ == "__main__":
    report()

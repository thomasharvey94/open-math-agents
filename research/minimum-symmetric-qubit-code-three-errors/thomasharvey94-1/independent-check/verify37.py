"""Independent exact verification of the 37-qubit permutation-invariant 3-error-correcting code.

Written separately from the session's check_pi37.py. Only the data file code37.json is shared.

Model: c0 = sum_w s_w u_w S_w over w in support (S_w = unnormalised Dicke state), c1 = X^{(x)n} c0,
so c1 has coefficient s_w u_w on S_{n-w}. For a Pauli string of type (x, y, z) (counts of X, Y, Z),
permutation invariance lets us put it on the first k = x+y+z qubits. Then
    <S_v, P S_w> = sum_{a in {0,1}^k} phase(a) * [ |flip(a)| - |a| == v - w ] * C(n-k, w-|a|),
with Y|b> = i(-1)^b |1-b>, Z|b> = (-1)^b |b>.
Conditions (Knill-Laflamme, all types with k <= 6): <c0,Pc1> = 0, <c1,Pc0> = 0, <c0,Pc0> = <c1,Pc1>.
Unknowns: Re/Im of u_w for w != 0 (u_0 = 1). Every condition is a real quadratic polynomial.
We (1) find 18 conditions whose polynomials span all of them exactly (rational Gaussian elimination),
(2) prove a unique zero of those 18 near the given point with a Krawczyk test in exact rationals.
"""
import json
import sys
from fractions import Fraction as F
from itertools import product
from math import comb


def pauli_matrix_element(n, x, y, z, v, w):
    """<S_v, P S_w> as a Gaussian integer (re, im) for P = X^x Y^y Z^z on the first k qubits."""
    k = x + y + z
    re = im = 0
    for a in product((0, 1), repeat=k):
        wa = sum(a)
        rest = w - wa
        if rest < 0 or rest > n - k:
            continue
        flipped = [1 - b for b in a[: x + y]] + list(a[x + y:])
        if sum(flipped) - wa != v - w:
            continue
        # phase: Y on positions x..x+y-1 gives i(-1)^b, Z on positions x+y..k-1 gives (-1)^b
        sign = 1
        for b in a[x: x + y]:
            sign *= -1 if b else 1
        for b in a[x + y:]:
            sign *= -1 if b else 1
        mult = comb(n - k, rest) * sign
        p = y % 4  # i^y
        r, i = [(1, 0), (0, 1), (-1, 0), (0, -1)][p]
        re += mult * r
        im += mult * i
    return re, im


def main(path):
    d = json.load(open(path))
    n = d["n"]
    sup = d["support"]
    s = [F(t) for t in d["scales"]]
    m = len(sup)
    assert sup[0] == 0 and all(w % 4 == 0 for w in sup), "unexpected support"
    nv = 2 * (m - 1)  # p_1..p_{m-1}, q_1..q_{m-1}

    # variable index for Re/Im of u_j (j>=1); u_0 = 1 is a constant
    def re_u(j):
        return {(): F(1)} if j == 0 else {(j - 1,): F(1)}

    def im_u(j):
        return {} if j == 0 else {(m - 1 + j - 1,): F(1)}

    def pmul(a, b):
        out = {}
        for ka, va in a.items():
            for kb, vb in b.items():
                key = tuple(sorted(ka + kb))
                out[key] = out.get(key, 0) + va * vb
        return {k: v for k, v in out.items() if v != 0}

    def padd(a, b, c=F(1)):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + c * v
        return {k: v for k, v in out.items() if v != 0}

    # conj(u_i) u_j = (Re_i Re_j + Im_i Im_j) + i (Re_i Im_j - Im_i Re_j)
    cr = {}
    ci = {}
    for i in range(m):
        for j in range(m):
            cr[i, j] = padd(pmul(re_u(i), re_u(j)), pmul(im_u(i), im_u(j)))
            ci[i, j] = padd(pmul(re_u(i), im_u(j)), pmul(im_u(i), re_u(j)), F(-1))

    w0 = lambda j: sup[j]          # weight of j-th term in c0
    w1 = lambda j: n - sup[j]      # weight of j-th term in c1

    def inner(wa, wb, x, y, z):
        """<c_a, P c_b> as (real poly, imag poly)."""
        R, I = {}, {}
        for i in range(m):
            for j in range(m):
                mr, mi = pauli_matrix_element(n, x, y, z, wa(i), wb(j))
                if mr == 0 and mi == 0:
                    continue
                sc = s[i] * s[j]
                # (cr + i ci)(mr + i mi)
                R = padd(R, cr[i, j], sc * mr)
                R = padd(R, ci[i, j], -sc * mi)
                I = padd(I, cr[i, j], sc * mi)
                I = padd(I, ci[i, j], sc * mr)
        return R, I

    polys = []
    types = [(x, y, z) for x in range(7) for y in range(7) for z in range(7) if x + y + z <= 6]
    for (x, y, z) in types:
        a = inner(w0, w1, x, y, z)
        b = inner(w1, w0, x, y, z)
        c0 = inner(w0, w0, x, y, z)
        c1 = inner(w1, w1, x, y, z)
        diff = (padd(c0[0], c1[0], F(-1)), padd(c0[1], c1[1], F(-1)))
        polys += [a[0], a[1], b[0], b[1], diff[0], diff[1]]
    nz = [p for p in polys if p]
    print(f"n={n} types={len(types)} conditions={len(polys)} nonzero={len(nz)}")

    # exact span: row-reduce coefficient vectors over all monomials
    monos = sorted({k for p in nz for k in p})
    col = {k: i for i, k in enumerate(monos)}
    rows = []
    for idx, p in enumerate(nz):
        v = [F(0)] * len(monos)
        for k, c in p.items():
            v[col[k]] = c
        rows.append((idx, v))
    basis = []  # (pivot col, vector, original index)
    for idx, v in rows:
        v = v[:]
        for pc, bv, _ in basis:
            if v[pc] != 0:
                f = v[pc] / bv[pc]
                v = [a - f * b for a, b in zip(v, bv)]
        piv = next((i for i, a in enumerate(v) if a != 0), None)
        if piv is not None:
            basis.append((piv, v, idx))
    rank = len(basis)
    print(f"rank of condition span = {rank} (unknowns = {nv})")
    assert rank == nv, "span rank differs from number of unknowns"
    chosen = [nz[i] for _, _, i in basis]  # each original polynomial is a combination of these

    # point and box
    y0 = [F(t) for t in d["re_u"][1:]] + [F(t) for t in d["im_u"][1:]]
    r = F(d["radius"])

    def evalp(p, pt):
        tot = F(0)
        for k, c in p.items():
            t = c
            for i in k:
                t *= pt[i]
            tot += t
        return tot

    G = [evalp(p, y0) for p in chosen]

    # Jacobian is affine: dP/dx_i = linear poly. J(x) = J(y0) + sum_l (x_l - y0_l) A_l
    def deriv(p, i):
        out = {}
        for k, c in p.items():
            cnt = k.count(i)
            if cnt == 0:
                continue
            kk = list(k)
            kk.remove(i)
            key = tuple(kk)
            out[key] = out.get(key, 0) + c * cnt
        return out

    D = [[deriv(p, i) for i in range(nv)] for p in chosen]
    J0 = [[evalp(D[a][i], y0) for i in range(nv)] for a in range(nv)]
    # |J(x) - J0| <= sum_l |dJ/dx_l| * r  (second derivatives are constants)
    Jrad = [[sum(abs(D[a][i].get((l,), F(0))) for l in range(nv)) * r for i in range(nv)] for a in range(nv)]

    # floating inverse of J0, then exact rationals
    import numpy as np
    Cf = np.linalg.inv(np.array([[float(v) for v in row] for row in J0]))
    C = [[F(float(v)) for v in row] for row in Cf]

    CG = [sum(C[a][b] * G[b] for b in range(nv)) for a in range(nv)]
    M = [[(F(1) if a == i else F(0)) - sum(C[a][b] * J0[b][i] for b in range(nv)) for i in range(nv)] for a in range(nv)]
    Mrad = [[sum(abs(C[a][b]) * Jrad[b][i] for b in range(nv)) for i in range(nv)] for a in range(nv)]
    worst = F(0)
    for a in range(nv):
        bound = abs(CG[a]) + sum((abs(M[a][i]) + Mrad[a][i]) * r for i in range(nv))
        worst = max(worst, bound / r)
    print(f"Krawczyk: max_i |K(X)_i - y0_i| / r = {float(worst):.3e} (must be < 1)")
    ok = worst < 1
    print("VERIFIED" if ok else "NOT VERIFIED")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1]) else 1)

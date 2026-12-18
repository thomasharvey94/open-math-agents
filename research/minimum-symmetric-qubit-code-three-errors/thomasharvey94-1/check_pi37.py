#!/usr/bin/env python3
"""Exact certificate: a 37-qubit permutation-invariant code correcting 3 errors.

Standard library only (fractions). Usage: python3 -I check_pi37.py code37.json

Code.  S_w = sum of all computational basis states of Hamming weight w (unnormalised
Dicke state).  For complex numbers u_w (w in W = {0,4,...,36}) and fixed positive
rationals s_w put b_w = s_w u_w and
    c0 = sum_{w in W} b_w S_w ,     c1 = X^{(x)37} c0 = sum_{w in W} b_w S_{37-w}.
Both are fixed by every permutation of the qubits.  Gauge: u_0 = 1.

Conditions (the brief's).  For every Pauli string P with at most 6 non-identity
factors: <c0,P c1> = 0, <c1,P c0> = 0, <c0,P c0> = <c1,P c1>.  For permutation-
invariant vectors these depend only on the type (x,y,z) = numbers of X,Y,Z factors,
so it suffices to take P = X^x Y^y Z^z on the first k = x+y+z qubits (84 types).
<S_w, P S_w'> is computed exactly as a Gaussian integer below.  With c0 != 0 and the
conditions holding (P = I gives <c0,c1> = 0 and |c0| = |c1|), c0/|c0|, c1/|c1| is an
admissible code in the brief's sense.

Proof steps checked here.
 1. Build all 84*3 complex conditions as real quadratic polynomials (real and
    imaginary parts) with exact rational coefficients in the 18 real unknowns
    Re u_w, Im u_w (w in W, w != 0).
 2. Exact Gaussian elimination: they span a space of dimension exactly 18 and every
    one of them is an exact rational linear combination of 18 chosen ones G.
    Hence any common zero of G is a common zero of all conditions.
 3. Krawczyk test in exact rational interval arithmetic: for the box X of radius r
    about the decimal point y~ from code37.json, K(X) lies in the interior of X, so
    G has a (unique) zero in X.  Since u_0 = 1, c0 != 0.  QED.
"""
import json, sys
from fractions import Fraction as Fr
from math import comb

def pauli_type_matrix(n, x, y, z, w, wp):
    """<S_w, P S_wp> for P = X^x Y^y Z^z (I elsewhere), as (re, im) integers.
    Y|b> = i(-1)^b |1-b>, Z|b> = (-1)^b |b>, X|b> = |1-b>.
    Expand S_wp = sum_u |u> (x) S^{(n-k)}_{wp-|u|} over the first k bits u; group u by
    its numbers of ones a, b, c in the X, Y, Z blocks."""
    k = x + y + z; tot = 0
    for a in range(x + 1):
        for b in range(y + 1):
            for c in range(z + 1):
                ones = a + b + c; rest = wp - ones
                if rest < 0 or rest > n - k: continue
                if (x - a) + (y - b) + c + rest != w: continue
                tot += comb(x, a) * comb(y, b) * comb(z, c) * (-1) ** (b + c) * comb(n - k, rest)
    ph = [(1, 0), (0, 1), (-1, 0), (0, -1)][y % 4]   # i^y
    return (tot * ph[0], tot * ph[1])

def build(n, W, s):
    """Return list of real quadratic forms Q (dict (i,j)->Fr, i<=j) in z = (Re u, Im u)
    of length 2|W|; c0 coefficient of S_w is s_w u_w, c1 coefficient of S_{n-w} is s_w u_w."""
    m = len(W); polys = []
    def form(pairs):
        # pairs: list of (sign, wa, wb, M) meaning sign * sum conj(b_wa) b_wb M
        re, im = {}, {}
        def add(d, i, j, v):
            if v == 0: return
            key = (i, j) if i <= j else (j, i)
            d[key] = d.get(key, 0) + v
        for sg, ia, ib, (Mr, Mi) in pairs:
            f = sg * s[ia] * s[ib]
            p, q, pp, qp = ia, m + ia, ib, m + ib      # z-indices of Re/Im u_a, u_b
            # conj(b_a) b_b = (pp'+qq') + i(pq'-qp')
            # real: Mr(pp'+qq') - Mi(pq'-qp') ; imag: Mi(pp'+qq') + Mr(pq'-qp')
            for d, A, Bc in ((re, Mr, -Mi), (im, Mi, Mr)):
                add(d, p, pp, f * A); add(d, q, qp, f * A)
                add(d, p, qp, f * Bc); add(d, q, pp, -f * Bc)
        return [ {k: v for k, v in re.items() if v != 0}, {k: v for k, v in im.items() if v != 0} ]
    types = [(x, y, z) for x in range(7) for y in range(7) for z in range(7) if x + y + z <= 6]
    for (x, y, z) in types:
        M = lambda w, wp: pauli_type_matrix(n, x, y, z, w, wp)
        e01, e10, d = [], [], []
        for ia, wa in enumerate(W):
            for ib, wb in enumerate(W):
                e01.append((1, ia, ib, M(wa, n - wb)))       # <c0, P c1>
                e10.append((1, ia, ib, M(n - wa, wb)))       # <c1, P c0>
                d.append((1, ia, ib, M(wa, wb)))             # <c0, P c0>
                d.append((-1, ia, ib, M(n - wa, n - wb)))    # -<c1, P c1>
        for pr in (e01, e10, d):
            polys += form(pr)
    return types, polys

def dehomog(Q, m):
    """Substitute Re u_0 = 1, Im u_0 = 0. Unknowns: v = (Re u_1..u_{m-1}, Im u_1..u_{m-1}).
    Return dict over monomials: () const, (i,) linear, (i,j) quadratic, i<=j."""
    def vidx(zi):
        if zi == 0: return 'one'
        if zi == m: return 'zero'
        return zi - 1 if zi < m else (m - 1) + (zi - m - 1)
    out = {}
    for (i, j), c in Q.items():
        a, b = vidx(i), vidx(j)
        if 'zero' in (a, b): continue
        if a == 'one' and b == 'one': key = ()
        elif a == 'one': key = (b,)
        elif b == 'one': key = (a,)
        else: key = (min(a, b), max(a, b))
        out[key] = out.get(key, 0) + c
    return {k: v for k, v in out.items() if v != 0}

def rank_select(polys):
    """Exact row reduction; return indices of a maximal independent subset (greedy in
    order) and the rank. Remaining polys are then in the span of the selected ones."""
    basis = []   # list of (pivot, row dict) in reduced form
    chosen = []
    for idx, p in enumerate(polys):
        r = dict(p)
        for piv, row in basis:
            if piv in r:
                f = r[piv]
                for k, v in row.items():
                    nv = r.get(k, 0) - f * v
                    if nv == 0: r.pop(k, None)
                    else: r[k] = nv
        if r:
            piv = min(r, key=lambda k: (len(k), k))
            f = r[piv]; r = {k: v / f for k, v in r.items()}
            # keep basis fully reduced on this pivot
            nb = []
            for pv, row in basis:
                if piv in row:
                    g = row[piv]
                    row = {k: row.get(k, 0) - g * r.get(k, 0) for k in set(row) | set(r)}
                    row = {k: v for k, v in row.items() if v != 0}
                nb.append((pv, row))
            basis = nb + [(piv, r)]
            chosen.append(idx)
    return chosen

def evalp(p, v):
    t = Fr(0)
    for k, c in p.items():
        if len(k) == 0: t += c
        elif len(k) == 1: t += c * v[k[0]]
        else: t += c * v[k[0]] * v[k[1]]
    return t

def jac_row(p, N):
    """Gradient of p as affine functions: list over j of (const, {l: coef})."""
    g = [[Fr(0), {}] for _ in range(N)]
    for k, c in p.items():
        if len(k) == 1: g[k[0]][0] += c
        elif len(k) == 2:
            a, b = k
            if a == b: g[a][1][a] = g[a][1].get(a, 0) + 2 * c
            else:
                g[a][1][b] = g[a][1].get(b, 0) + c
                g[b][1][a] = g[b][1].get(a, 0) + c
    return g

def inv_float(A):
    n = len(A); M = [list(map(float, r)) + [1.0 if i == j else 0.0 for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c])); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [v / pv for v in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [[Fr(v) for v in r[n:]] for r in M]

def main(path):
    D = json.load(open(path))
    n = D['n']; W = D['support']; m = len(W)
    assert n == 37 and W == list(range(0, 37, 4))
    s = [Fr(v) for v in D['scales']]; assert all(v > 0 for v in s) and s[0] == 1
    types, forms = build(n, W, s)
    assert len(types) == 84
    polys = [dehomog(Q, m) for Q in forms]
    nonzero = [p for p in polys if p]
    N = 2 * (m - 1)
    chosen = rank_select(nonzero)
    print('conditions (real parts):', len(polys), ' nonzero after ansatz:', len(nonzero), ' exact rank:', len(chosen))
    assert len(chosen) == N, 'span dimension must equal number of unknowns'
    G = [nonzero[i] for i in chosen]
    # Krawczyk test
    yt = [Fr(v) for v in D['re_u'][1:]] + [Fr(v) for v in D['im_u'][1:]]
    r = Fr(D['radius'])
    F = [evalp(p, yt) for p in G]
    JR = [jac_row(p, N) for p in G]
    Jt = [[g[0] + sum(c * yt[l] for l, c in g[1].items()) for g in row] for row in JR]
    rho = [[sum(abs(c) for c in g[1].values()) * r for g in row] for row in JR]  # |J(X)-J(y~)| <= rho
    C = inv_float(Jt)
    CJ = [[sum(C[i][k] * Jt[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
    ok = True; worst = Fr(0)
    for i in range(N):
        center_shift = abs(sum(C[i][k] * F[k] for k in range(N)))
        rad = sum((abs((1 if i == j else 0) - CJ[i][j]) + sum(abs(C[i][k]) * rho[k][j] for k in range(N))) * r for j in range(N))
        if not center_shift + rad < r: ok = False
        worst = max(worst, (center_shift + rad) / r)
    print('max residual |G(y~)|:', float(max(abs(f) for f in F)), ' Krawczyk ratio (must be < 1):', float(worst))
    assert ok, 'Krawczyk inclusion failed'
    print('CERTIFIED: an exact 37-qubit permutation-invariant code correcting 3 errors exists in the box.')

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'code37.json')

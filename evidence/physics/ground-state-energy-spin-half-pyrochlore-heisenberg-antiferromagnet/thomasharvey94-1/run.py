"""Exact pyrochlore variational bound with shifted two-ring packets.

The ring matching ansatz, seed tables, and much of the verifier are adapted from
stalkermustang, Open Math Agents PR 222502, under Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/pull/222502

The ring coordinates and selected 24-site spin-operator and trial-vector routines
are adapted from futurum-dev, Open Math Agents PR 219244, under Apache-2.0.
https://github.com/lefttosolve2/open-math-agents/pull/219244
This contribution optimizes the inter-ring trial packets with edge-dependent
Gram shifts and tightens the terminal monomer probability intervals.
"""
import os

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"
import itertools
import json
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd, isqrt
import numpy as np


def log(*items):
    print(*items, flush=True)


NS = 24  # sites per ring


NB = 40  # bonds per ring


BITS = 15  # the integer vector psi0 has entries of magnitude <= 2^BITS


BASE_RINGS = [
    [
        (5, 4, 1),
        (5, 5, 0),
        (6, 5, -1),
        (7, 4, -1),
        (7, 3, 0),
        (6, 3, 1),
        (8, 3, -1),
        (8, 4, 0),
        (9, 5, 0),
        (10, 5, -1),
        (10, 4, -2),
        (9, 3, -2),
        (5, 6, -1),
        (5, 7, -2),
        (6, 8, -2),
        (7, 8, -1),
        (7, 7, 0),
        (6, 6, 0),
        (8, 7, -1),
        (8, 8, 0),
        (9, 8, 1),
        (10, 7, 1),
        (10, 6, 0),
        (9, 6, -1),
    ],
    [
        (5, 7, -6),
        (5, 6, -5),
        (6, 5, -5),
        (7, 5, -6),
        (7, 6, -7),
        (6, 7, -7),
        (8, 5, -7),
        (8, 6, -6),
        (9, 6, -5),
        (10, 5, -5),
        (10, 4, -6),
        (9, 4, -7),
        (5, 5, -4),
        (5, 4, -3),
        (6, 4, -2),
        (7, 5, -2),
        (7, 6, -3),
        (6, 6, -4),
        (8, 5, -3),
        (8, 6, -2),
        (9, 7, -2),
        (10, 7, -3),
        (10, 6, -4),
        (9, 5, -4),
    ],
    [
        (5, 3, -2),
        (5, 2, -1),
        (6, 1, -1),
        (7, 1, -2),
        (7, 2, -3),
        (6, 3, -3),
        (8, 1, -3),
        (8, 2, -2),
        (9, 2, -1),
        (10, 1, -1),
        (10, 0, -2),
        (9, 0, -3),
        (5, 1, 0),
        (5, 0, 1),
        (6, 0, 2),
        (7, 1, 2),
        (7, 2, 1),
        (6, 2, 0),
        (8, 1, 1),
        (8, 2, 2),
        (9, 3, 2),
        (10, 3, 1),
        (10, 2, 0),
        (9, 1, 0),
    ],
    [
        (5, 0, -3),
        (5, 1, -4),
        (6, 1, -5),
        (7, 0, -5),
        (7, -1, -4),
        (6, -1, -3),
        (8, -1, -5),
        (8, 0, -4),
        (9, 1, -4),
        (10, 1, -5),
        (10, 0, -6),
        (9, -1, -6),
        (5, 2, -5),
        (5, 3, -6),
        (6, 4, -6),
        (7, 4, -5),
        (7, 3, -4),
        (6, 2, -4),
        (8, 3, -5),
        (8, 4, -4),
        (9, 4, -3),
        (10, 3, -3),
        (10, 2, -4),
        (9, 2, -5),
    ],
]


BASIS = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]


def in_fcc(v):
    return all(c % 2 == 0 for c in v) and sum(v) % 4 == 0


def is_site(p):
    return any(in_fcc((p[0] - b[0], p[1] - b[1], p[2] - b[2])) for b in BASIS)


def is_bond(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q)) == 2


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def in_lattice(d, lat):
    """Is the integer vector d an integer combination of the rows of lat?  (Cramer's rule.)"""
    D = det3(lat)
    for k in range(3):
        m = [list(r) for r in lat]
        m[k] = list(d)
        if det3(m) % D != 0:
            return False
    return True


def check_tiling(RINGS, LAT):
    """The translates of the cluster by the lattice LAT partition the set of pyrochlore sites."""
    R = len(RINGS)
    sites = [p for ring in RINGS for p in ring]
    if not (all(len(ring) == NS for ring in RINGS)):
        raise ArithmeticError("ring certificate check failed")
    if not (all(is_site(p) for p in sites) and len(set(sites)) == NS * R):
        raise ArithmeticError("ring certificate check failed")
    # sanity check of the model: every site has exactly 6 nearest neighbours (squared distance 2)
    nbv = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(c * c for c in v) == 2]
    for p in sites:
        if not (sum(is_site((p[0] + v[0], p[1] + v[1], p[2] + v[2])) for v in nbv) == 6):
            raise ArithmeticError("ring certificate check failed")
    # LAT is a sublattice of the fcc translation lattice F, of index NS*R/4 (a cell of F has volume 16),
    # so there are exactly NS*R classes of sites modulo LAT
    if not (all(in_fcc(g) for g in LAT)):
        raise ArithmeticError("ring certificate check failed")
    D = abs(det3(LAT))
    if not (D % 16 == 0 and 4 * (D // 16) == NS * R):
        raise ArithmeticError("ring certificate check failed")
    # the NS*R cluster sites are pairwise inequivalent modulo LAT: one site in every class
    for p, q in itertools.combinations(sites, 2):
        if not (not in_lattice((p[0] - q[0], p[1] - q[1], p[2] - q[2]), LAT)):
            raise ArithmeticError("ring certificate check failed")


def find_bonds(RINGS):
    """All nearest-neighbour bonds between sites of the cluster."""
    R = len(RINGS)
    # bonds inside each ring: the same index pairs for every ring
    def ring_bonds(ring):
        return sorted((i, j) for i in range(NS) for j in range(i + 1, NS) if is_bond(ring[i], ring[j]))

    REFB = ring_bonds(RINGS[0])
    if not (len(REFB) == NB):
        raise ArithmeticError("ring certificate check failed")
    for ring in RINGS:
        if not (ring_bonds(ring) == REFB):
            raise ArithmeticError("ring certificate check failed")
    # bonds between different rings: they must form complete 2x2 blocks {i1,i2} x {j1,j2} ("links"),
    # so that their sum is (S_i1 + S_i2).(S_j1 + S_j2)
    links = []  # (ring a, (i1, i2), ring b, (j1, j2)) with a < b
    for a in range(R):
        for b in range(a + 1, R):
            todo = {(i, j) for i in range(NS) for j in range(NS) if is_bond(RINGS[a][i], RINGS[b][j])}
            while todo:
                i, j = min(todo)
                I = tuple(sorted(set(x for x, y in todo if y == j)))
                J = tuple(sorted(set(y for x, y in todo if x == i)))
                if not (len(I) == 2 and len(J) == 2):
                    raise ArithmeticError("ring certificate check failed")
                block = {(x, y) for x in I for y in J}
                if not (block <= todo):
                    raise ArithmeticError("ring certificate check failed")
                todo -= block
                links.append((a, I, b, J))
    return REFB, links


class Sector:
    """States of NS spins with k up spins (bit i = 1: site i up), in increasing order."""

    def __init__(self, k, popc, bonds):
        allst = np.arange(1 << NS, dtype=np.int32)
        self.st = allst[popc == k]
        self.dim = len(self.st)
        self.rank = np.full(1 << NS, -1, dtype=np.int32)
        self.rank[self.st] = np.arange(self.dim, dtype=np.int32)
        del allst
        self.bonds = bonds
        self.diag = None

    def build(self):
        """tables for the action of 4*H_ring on this sector"""
        self.diag = np.zeros(self.dim, dtype=np.int64)
        self.idx = []
        for (i, j) in self.bonds:
            diff = ((self.st >> i) & 1) != ((self.st >> j) & 1)
            self.diag += np.where(diff, -1, 1)
            t = self.rank[self.st ^ ((1 << i) | (1 << j))]
            if not (t[diff].min() >= 0):
                raise ArithmeticError("ring certificate check failed")
            self.idx.append(np.where(diff, t, self.dim).astype(np.int32))  # index dim = padded zero

    def free(self):
        self.diag = None
        self.idx = None

    def h4(self, x):
        """4*H_ring x, where H_ring = sum over the ring bonds of S_i.S_j and
        4 S_i.S_j = sigma^z_i sigma^z_j + 2 (S^+_i S^-_j + S^-_i S^+_j)  (an integer matrix).
        Works for float64 (Lanczos guess) and for int64 (exact) vectors."""
        xp = np.concatenate([x, np.zeros(1, dtype=x.dtype)])
        y = self.diag.astype(x.dtype) * x
        for t in self.idx:
            y += 2 * xp[t]
        return y

    def sig(self, i):
        """diagonal of sigma^z_i = 2 S^z_i"""
        return (2 * ((self.st >> i) & 1) - 1).astype(np.int64)


def exact_dot(u, w):
    """Use the uniform integer overflow bound checked in algebra_on_ring."""
    return int(np.dot(u.astype(np.int64, copy=False), w.astype(np.int64, copy=False)))


def lanczos_ground(sec, nrestart=6, K=10):
    """Floating-point guess for the ground state of the ring in the Sz=0 sector, in the
    subspace even under the global spin flip (which reverses the state order).  Only a guess:
    nothing below relies on its accuracy."""
    rng = np.random.default_rng(12345)
    v = rng.standard_normal(sec.dim)
    v = v + v[::-1]
    v /= np.linalg.norm(v)
    theta = None
    for it in range(nrestart):
        V = [v]
        al = []
        be = []
        for j in range(min(K, sec.dim)):
            w = sec.h4(V[j])
            al.append(float(w @ V[j]))
            for rep in range(2):
                for q in V:
                    w -= (w @ q) * q
            b = float(np.linalg.norm(w))
            if b < 1e-9 or j == min(K, sec.dim) - 1:
                break
            be.append(b)
            V.append(w / b)
        k = len(al)
        Tm = np.diag(al) + np.diag(be[: k - 1], 1) + np.diag(be[: k - 1], -1)
        ev, evec = np.linalg.eigh(Tm)
        v = sum(evec[j, 0] * V[j] for j in range(k))
        v = v + v[::-1]
        v /= np.linalg.norm(v)
        theta = ev[0]
        del V
        log("  Lanczos restart %d: E_ring/site ~ %.9f" % (it, theta / (4 * NS)))
    return v, theta


def to_int(x, bits):
    """round a float vector to an integer vector with entries of magnitude <= 2^bits"""
    return np.rint(x * ((1 << bits) / np.abs(x).max())).astype(np.int32)


def raise_map(S0, S1, e):
    """index data for T^+_e = S^+_{i1} + S^+_{i2} from the Sz=0 sector to the Sz=+1 sector:
    for a state t of the Sz=+1 sector with spin i up, (S^+_i v)[t] = v[t with spin i down]."""
    out = []
    for i in e:
        up = np.nonzero((S1.st >> i) & 1)[0]
        src = S0.rank[S1.st[up] ^ (1 << i)]
        if not (src.min() >= 0):
            raise ArithmeticError("ring certificate check failed")
        out.append((up, src))
    return out


def raise_end(S1, rmap, v):
    out = np.zeros(S1.dim, dtype=np.int64)
    for up, src in rmap:
        out[up] += v[src]
    return out


def algebra_on_ring(bonds, ends):
    """Gram, local energy, and endpoint spin operators in three magnetization sectors."""
    all_states = np.arange(1 << NS, dtype=np.int32)
    counts = np.zeros(len(all_states), dtype=np.int8)
    for i in range(NS):
        counts += ((all_states >> i) & 1).astype(np.int8)
    del all_states
    neutral = Sector(NS // 2, counts, bonds)
    raised = Sector(NS // 2 + 1, counts, bonds)
    # The first factor has amplitudes at most 2^(BITS+1), checked in
    # store_symmetric. The second is a stored vector or the image of one under
    # 4*H_ring (row absolute sum at most 3 per bond), Z (norm at most 2), or
    # the two-spin raising map (row absolute sum at most 2).
    max_amplitude = 1 << (BITS + 1)
    max_row_sum = max(3 * len(bonds), 2)
    if max(neutral.dim, raised.dim) * max_row_sum * max_amplitude**2 >= 1 << 62:
        raise ArithmeticError("integer dot products could overflow")
    del counts
    neutral.build()
    guess, _ = lanczos_ground(neutral)
    vacuum = to_int(guess, BITS)
    del guess

    neutral_vectors = [vacuum] + [
        ((neutral.sig(i) + neutral.sig(j)) * vacuum).astype(np.int32) for i, j in ends
    ]
    parity = [1] + [-1] * len(ends)
    for v, s in zip(neutral_vectors, parity):
        if not np.array_equal(v[::-1], s * v):
            raise ArithmeticError("neutral-sector spin-flip parity")
    m = len(ends)
    dim = 1 + 3 * m
    gram = [[0] * dim for _ in range(dim)]
    h4 = [[0] * dim for _ in range(dim)]

    def store_symmetric(sector, vectors, offsets):
        for b, v in enumerate(vectors):
            if int(np.abs(v).max()) > 2 ** (BITS + 1):
                raise ArithmeticError("local state amplitude")
            hv = sector.h4(v.astype(np.int64))
            for a in range(b + 1):
                g, h = exact_dot(vectors[a], v), exact_dot(vectors[a], hv)
                for off in offsets:
                    gram[off + a][off + b] = gram[off + b][off + a] = g
                    h4[off + a][off + b] = h4[off + b][off + a] = h

    store_symmetric(neutral, neutral_vectors, [0])
    neutral.free()
    raised.build()
    plus_vectors = [
        raise_end(raised, raise_map(neutral, raised, e), vacuum).astype(np.int32) for e in ends
    ]
    plus, mnus = 1 + m, 1 + 2 * m
    store_symmetric(raised, plus_vectors, [plus, mnus])
    raised.free()
    z, raising = {}, {}
    for e in ends[:-1]:
        i, j = e
        z0 = neutral.sig(i) + neutral.sig(j)
        z1 = raised.sig(i) + raised.sig(j)
        zm = [[0] * dim for _ in range(dim)]
        pm = [[0] * dim for _ in range(dim)]
        rmap = raise_map(neutral, raised, e)
        for b, v in enumerate(neutral_vectors):
            vv = z0 * v
            for a in range(b + 1):
                zm[a][b] = zm[b][a] = exact_dot(neutral_vectors[a], vv)
            up = raise_end(raised, rmap, v)
            for a, v1 in enumerate(plus_vectors):
                value = exact_dot(v1, up)
                pm[plus + a][b] = value
                pm[b][mnus + a] = parity[b] * value
        for b, v in enumerate(plus_vectors):
            vv = z1 * v
            for a in range(b + 1):
                value = exact_dot(plus_vectors[a], vv)
                zm[plus + a][plus + b] = zm[plus + b][plus + a] = value
                zm[mnus + a][mnus + b] = zm[mnus + b][mnus + a] = -value
        z[e], raising[e] = zm, pm
    labels = [0] + [(sector, e, 0) for sector in ("z", "p", "m") for e in ends]
    return labels, gram, h4, z, raising


def translation_links():
    """The 24 undirected pairs of rings per 96-site primitive supercell."""
    rings = BASE_RINGS
    periods = [(0, 0, 8), (0, 8, 0), (6, 4, 2)]
    check_tiling(rings, periods)
    bonds = find_bonds(rings[:1])[0]
    bounds = [[(min(p[t] for p in ring), max(p[t] for p in ring)) for t in range(3)] for ring in rings]
    graph = {}
    for a, ring in enumerate(rings):
        for shift in itertools.product(range(-2, 3), repeat=3):
            offset = tuple(sum(k * g[t] for k, g in zip(shift, periods)) for t in range(3))
            for b, other in enumerate(rings):
                if (shift, b) <= ((0, 0, 0), a):
                    continue
                if any(
                    bounds[a][t][1] + 1 < bounds[b][t][0] + offset[t]
                    or bounds[a][t][0] - 1 > bounds[b][t][1] + offset[t]
                    for t in range(3)
                ):
                    continue
                copy = [tuple(q[t] + offset[t] for t in range(3)) for q in other]
                local, contacts = find_bonds([ring, copy])
                if local != bonds:
                    raise ArithmeticError("local bond pattern")
                if contacts:
                    graph[a, b, shift] = [(x, y) for _, x, _, y in contacts]
    ends = sorted({e for pairs in graph.values() for pair in pairs for e in pair})
    for ring_type in range(4):
        incident = [
            e
            for (a, b, shift), pairs in graph.items()
            for x, y in pairs
            for typ, e in ((a, x), (b, y))
            if typ == ring_type
        ]
        if sorted(incident) != ends:
            raise ArithmeticError("each label must name a unique partner")
        for i in range(NS):
            degree = sum(i in pair for pair in bonds) + 2 * sum(i in e for e in incident)
            if degree != 6:
                raise ArithmeticError("missing or repeated physical bonds")
    return bonds, ends, graph


def hourglass_lower():
    """Minimum of the weighted seven-spin hourglass by angular-momentum addition."""

    def casimir(two_spin):
        return Fraction(two_spin * (two_spin + 2), 4)

    levels = []
    for a, b in itertools.product((1, 3), repeat=2):
        for ell in range(abs(a - b), a + b + 1, 2):
            for total in range(abs(ell - 1), ell + 2, 2):
                triangles = casimir(a) + casimir(b) - Fraction(9, 2)
                central = casimir(total) - casimir(ell) - Fraction(3, 4)
                levels.append((triangles + 3 * central) / 16)
    return min(levels)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def orthogonal_tags(matrix, vacuum_norm, seeds):
    """Unnormalised integer Gram-Schmidt, followed by a rational scale."""
    basis = []
    metric_basis = []
    norms = []
    for seed in seeds:
        v = list(seed)
        for u, gu, nu in zip(basis, metric_basis, norms):
            inner = dot(gu, v)
            if inner:
                divisor = gcd(inner, nu)
                a, b = nu // divisor, inner // divisor
                v = [a * x - b * y for x, y in zip(v, u)]
                content = reduce(gcd, v)
                v = [x // content for x in v]
        gv = [dot(row, v) for row in matrix]
        nv = dot(v, gv)
        if nv <= 0 or any(dot(gu, v) for gu in metric_basis):
            raise ArithmeticError("local tags are dependent or fail orthogonality")
        basis.append(v)
        metric_basis.append(gv)
        norms.append(nv)
    scales = [Fraction(2**40, isqrt((norm << 80) // vacuum_norm)) for norm in norms]
    return list(zip(basis, scales))


class RingOperators:
    """Exact matrix elements in the vacuum and the three tagged spin sectors."""

    def __init__(self, algebra, ends, seeds):
        labels, gram, h4, z, raising = algebra
        raw_ends = ends + [(0, 0)]
        expected = [0] + [(s, e, 0) for s in ("z", "p", "m") for e in raw_ends]
        if labels != expected:
            raise ValueError("unexpected local basis")
        self.scale = gram[0][0]
        self.energy = Fraction(h4[0][0], 4 * self.scale)
        self.matrices = {("G", None): gram, ("H4", None): h4}
        self.matrices.update({("Z", e): v for e, v in z.items()})
        self.matrices.update({("P", e): v for e, v in raising.items()})
        self.vectors = {None: ([0], [1], Fraction(1))}
        m = len(raw_ends)
        for name, order, which in (("z", 0, 0), ("p", 1, 1), ("m", 2, 1)):
            ids = list(range(1 + order * m, 1 + (order + 1) * m))
            metric = [[gram[i][j] for j in ids] for i in ids]
            tags = orthogonal_tags(metric, self.scale, seeds[which])
            for e, (v, s) in zip(ends, tags):
                self.vectors[name, e] = (ids, v, s)
        for a in self.vectors:
            for b in self.vectors:
                if a != b and self.entry("G", None, a, b):
                    raise ArithmeticError("global tag check failed")

    @lru_cache(maxsize=None)
    def entry(self, kind, edge, a, b):
        ia, va, sa = self.vectors[a]
        ib, vb, sb = self.vectors[b]
        matrix = self.matrices[kind, edge]
        total = sum(x * sum(matrix[i][j] * y for j, y in zip(ib, vb)) for i, x in zip(ia, va))
        return Fraction(total, self.scale) * sa * sb


def packet_data(operators, contacts, shift):
    """A nonnormalised two-ring packet using only the partner's assigned labels."""
    vacuum = [(None, None)]
    blocks = []
    for x, _ in contacts:
        for _, y in contacts:
            blocks.append([(("z", x), ("z", y))])
            blocks.append([(("p", x), ("m", y)), (("m", x), ("p", y))])
    entry = operators.entry

    def element(left, right):
        a, b = left
        c, d = right
        g1, g2 = entry("G", None, a, c), entry("G", None, b, d)
        norm = g1 * g2
        h4 = entry("H4", None, a, c) * g2 + g1 * entry("H4", None, b, d)
        for x, y in contacts:
            h4 += entry("Z", x, a, c) * entry("Z", y, b, d)
            h4 += 2 * (
                entry("P", x, a, c) * entry("P", y, d, b) + entry("P", x, c, a) * entry("P", y, b, d)
            )
        return norm, h4 / 4 - 2 * operators.energy * norm

    def block_element(left, right):
        vals = [element(s, t) for s in left for t in right]
        return sum(x for x, y in vals), sum(y for x, y in vals)

    v = [block_element(vacuum, B)[1] for B in blocks]
    both = [[block_element(A, B) for B in blocks] for A in blocks]
    gap = np.array([[float(h) for n, h in row] for row in both])
    metric = np.array([[float(n) for n, h in row] for row in both])
    guess = -np.linalg.solve(gap + float(shift) * metric, np.array([float(x) for x in v]))
    t = [Fraction(round(float(x) * 2**27), 2**27) for x in guess]
    activity = sum(x * y * n for x, row in zip(t, both) for y, (n, h) in zip(t, row))
    delta = 2 * dot(t, v) + sum(x * y * h for x, row in zip(t, both) for y, (n, h) in zip(t, row))
    if activity < 0 or delta >= 0:
        raise ArithmeticError("invalid packet energy or norm")
    return activity, delta


def matching_upper(links, algebra, seeds, depth=4):
    ends = sorted({e for pairs in links.values() for pair in pairs for e in pair})
    operators = RingOperators(algebra, ends, seeds)
    unit = 2**44
    edges = {}
    adjacent = [[] for _ in range(4)]
    gram_shifts = (
        6351, 6354, 6006, 6430, 6430, 6431, 6351, 6006,
        6354, 6006, 6430, 6006, 6006, 6351, 6431, 6428,
        6430, 6006, 6354, 6354, 6006, 6428, 6006, 6351,
    )
    for ((a, b, shift), contacts), chosen in zip(links.items(), gram_shifts, strict=True):
        activity, delta = packet_data(operators, contacts, Fraction(chosen, 10000))
        lo, hi = int(activity * unit), -((-activity * unit) // 1)
        cost = -((-delta * unit) // 1)
        if cost >= 0:
            raise ArithmeticError("rounded energy correction has wrong sign")
        edges[a, b, shift] = cost
        adjacent[a].append((b, shift, lo, hi))
        adjacent[b].append((a, tuple(-x for x in shift), lo, hi))

    unconditional_lower = [
        unit**2 // (unit + sum(upper for _, _, _, upper in neighbors))
        for neighbors in adjacent
    ]

    def vacancy(vertex, deleted, steps, lower):
        # Return a directed integer bound for unit times the monomer probability.
        a, x, y, z = vertex
        denom = unit**2
        blocked = deleted | {vertex}
        for b, (dx, dy, dz), lo, hi in adjacent[a]:
            nxt = (b, x + dx, y + dy, z + dz)
            if nxt not in deleted:
                weight = hi if lower else lo
                if steps:
                    neighbor = vacancy(nxt, blocked, steps - 1, not lower)
                else:
                    neighbor = unit if lower else unconditional_lower[b]
                denom += weight * neighbor
        return unit**3 // denom if lower else -(-(unit**3) // denom)

    energy = operators.energy * 4
    for (a, b, (dx, dy, dz)), cost in edges.items():
        u, v = (a, 0, 0, 0), (b, dx, dy, dz)
        m1 = vacancy(u, set(), depth, True)
        m2 = vacancy(v, {u}, depth, True)
        energy += Fraction(cost * m1 * m2, unit**3)
    return energy / 96


TAG_SEEDS = [
    [
        [
            362525,
            -63565,
            80192,
            140105,
            -51224,
            -52632,
            -64731,
            550,
            -44226,
            5269,
            -59806,
            -45331,
            -85696,
            -89527,
            3731,
            -89648,
            49312,
        ],
        [
            -14253,
            265828,
            -80,
            -14253,
            2241,
            2846,
            3578,
            6797,
            2241,
            6797,
            3579,
            2846,
            3793,
            3731,
            3343,
            3731,
            0,
        ],
        [
            49568,
            -49393,
            372034,
            110815,
            -35746,
            -37416,
            -53635,
            -182,
            -46109,
            5874,
            -60435,
            -46222,
            -81462,
            -86198,
            3793,
            -85194,
            49312,
        ],
        [
            78857,
            -63565,
            80192,
            423773,
            -33863,
            -36524,
            -53005,
            -787,
            -61587,
            6607,
            -71532,
            -61438,
            -85696,
            -90653,
            3731,
            -88523,
            49312,
        ],
        [
            -87029,
            -47072,
            -40927,
            -8421,
            398330,
            84594,
            112881,
            -17281,
            -94207,
            6759,
            -93551,
            -90099,
            -57035,
            -68633,
            3578,
            -55903,
            49312,
        ],
        [
            -87659,
            -46466,
            -41819,
            -10304,
            85373,
            376437,
            83591,
            -3108,
            -90878,
            6821,
            -89097,
            -85865,
            -41819,
            -57537,
            2846,
            -40425,
            49312,
        ],
        [
            -98755,
            -45734,
            -57035,
            -25782,
            114662,
            84594,
            396549,
            -17281,
            -95332,
            6759,
            -92425,
            -90099,
            -40927,
            -56908,
            2241,
            -38542,
            49312,
        ],
        [
            3578,
            6797,
            2846,
            2241,
            -14253,
            -80,
            -14253,
            265828,
            3731,
            3343,
            3731,
            3793,
            2846,
            3579,
            6797,
            2241,
            0,
        ],
        [
            -69668,
            -47072,
            -40928,
            -25782,
            -83844,
            -81293,
            -86750,
            703,
            387968,
            -11225,
            106080,
            75788,
            -57035,
            -56908,
            3578,
            -67629,
            49312,
        ],
        [
            2241,
            6797,
            2846,
            3579,
            3731,
            3793,
            3731,
            3343,
            -14253,
            265827,
            -14253,
            -80,
            2846,
            2241,
            6797,
            3578,
            0,
        ],
        [
            -87029,
            -45734,
            -57035,
            -37508,
            -84969,
            -81293,
            -85625,
            703,
            104299,
            -11225,
            389749,
            75788,
            -40927,
            -39547,
            2241,
            -55903,
            49312,
        ],
        [
            -71551,
            -46466,
            -41819,
            -26411,
            -80515,
            -77059,
            -82296,
            765,
            75010,
            2948,
            76791,
            367631,
            -41819,
            -41429,
            2846,
            -56533,
            49312,
        ],
        [
            -116320,
            -45520,
            -81462,
            -55073,
            -51853,
            -37416,
            -37527,
            -182,
            -62216,
            5874,
            -44328,
            -46221,
            372034,
            79689,
            -80,
            80693,
            49312,
        ],
        [
            -119649,
            -45582,
            -85696,
            -59527,
            -62950,
            -52632,
            -53005,
            550,
            -61587,
            5269,
            -42445,
            -45330,
            80191,
            392647,
            -14253,
            109982,
            49312,
        ],
        [
            3731,
            3343,
            3793,
            3731,
            3578,
            2846,
            2241,
            6797,
            3578,
            6797,
            2241,
            2846,
            -80,
            -14253,
            265828,
            -14253,
            0,
        ],
        [
            -120774,
            -45582,
            -85696,
            -58401,
            -51224,
            -36524,
            -35644,
            -787,
            -73312,
            6607,
            -59806,
            -61438,
            80191,
            108978,
            -14253,
            393651,
            49312,
        ],
    ],
    [
        [
            599307,
            49582,
            113410,
            111524,
            -87097,
            -86887,
            -101160,
            9343,
            -47891,
            -1114,
            -74962,
            -51655,
            -121194,
            -125192,
            5277,
            -128204,
            -69738,
        ],
        [
            -20156,
            375937,
            -113,
            -20156,
            3168,
            4025,
            5061,
            9612,
            3169,
            9612,
            5061,
            4024,
            5364,
            5277,
            4728,
            5277,
            0,
        ],
        [
            156718,
            69625,
            526138,
            70102,
            -65207,
            -65367,
            -85469,
            8307,
            -50554,
            -258,
            -75852,
            -52914,
            -115206,
            -120484,
            5364,
            -121904,
            -69738,
        ],
        [
            198140,
            49582,
            113410,
            512690,
            -62545,
            -64107,
            -84578,
            7451,
            -72443,
            779,
            -91543,
            -74434,
            -121194,
            -126783,
            5277,
            -126612,
            -69738,
        ],
        [
            -36461,
            72907,
            -57880,
            -98527,
            548671,
            107183,
            150023,
            -15874,
            -118575,
            994,
            -122685,
            -114968,
            -80660,
            -95641,
            5061,
            -80480,
            -69738,
        ],
        [
            -37352,
            73763,
            -59141,
            -101189,
            106083,
            519912,
            108601,
            4169,
            -113867,
            1082,
            -116386,
            -108980,
            -59140,
            -79950,
            4025,
            -58590,
            -69738,
        ],
        [
            -53043,
            74799,
            -80661,
            -123078,
            147504,
            107183,
            551190,
            -15874,
            -120167,
            994,
            -121093,
            -114968,
            -57880,
            -79059,
            3169,
            -55928,
            -69738,
        ],
        [
            5061,
            9612,
            4025,
            3169,
            -20156,
            -113,
            -20156,
            375937,
            5277,
            4728,
            5277,
            5364,
            4025,
            5061,
            9612,
            3169,
            0,
        ],
        [
            -11910,
            72907,
            -57881,
            -123078,
            -133229,
            -127420,
            -132302,
            9559,
            563326,
            -24438,
            159639,
            119635,
            -80660,
            -79059,
            5061,
            -97062,
            -69738,
        ],
        [
            3168,
            9612,
            4025,
            5061,
            5277,
            5364,
            5277,
            4728,
            -20156,
            375937,
            -20156,
            -113,
            4025,
            3169,
            9613,
            5061,
            0,
        ],
        [
            -36462,
            74799,
            -80661,
            -139660,
            -134820,
            -127420,
            -130710,
            9559,
            162158,
            -24438,
            560807,
            119635,
            -57880,
            -54508,
            3169,
            -80480,
            -69738,
        ],
        [
            -14572,
            73763,
            -59141,
            -123969,
            -128521,
            -121432,
            -126002,
            9647,
            120736,
            -4395,
            118217,
            532364,
            -59140,
            -57170,
            4025,
            -81370,
            -69738,
        ],
        [
            -77886,
            75103,
            -115206,
            -164502,
            -87987,
            -65367,
            -62688,
            8307,
            -73333,
            -258,
            -53072,
            -52914,
            526138,
            114119,
            -113,
            112698,
            -69738,
        ],
        [
            -82593,
            75015,
            -121194,
            -170802,
            -103678,
            -86886,
            -84578,
            9343,
            -72443,
            -1114,
            -50410,
            -51654,
            113409,
            556709,
            -20156,
            154121,
            -69738,
        ],
        [
            5277,
            4728,
            5364,
            5277,
            5061,
            4025,
            3169,
            9612,
            5061,
            9613,
            3168,
            4025,
            -113,
            -20156,
            375937,
            -20156,
            0,
        ],
        [
            -84185,
            75015,
            -121194,
            -169210,
            -87096,
            -64106,
            -60026,
            7451,
            -89025,
            779,
            -74961,
            -74434,
            113409,
            155541,
            -20156,
            555289,
            -69738,
        ],
    ],
]


def main():
    bonds, ends, links = translation_links()
    print("Verified the periodic tiling and its inter-ring bonds.", flush=True)
    algebra = algebra_on_ring(bonds, ends + [(0, 0)])
    print("Verified local integer spin operators.", flush=True)
    energy = matching_upper(links, algebra, TAG_SEEDS)
    rounded = -((-energy * 10**9) // 1)
    print(json.dumps({"interval": [str(hourglass_lower()), str(Fraction(rounded, 10**9))]}))


if __name__ == "__main__":
    main()

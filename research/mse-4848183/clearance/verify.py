"""Exact certificate for travel clearance of eleven straight segments on a 3×3×3 grid.

Run with Python 3.10+, SymPy and a C++20 compiler: python verify.py
Only the files verify.py and cover.cpp are inputs. All intermediate data is regenerated.
"""
import os
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, count, permutations, product
from math import gcd
from pathlib import Path
import sympy as sp

if not __debug__:
    raise RuntimeError('Run with Python assertions enabled.')

POINTS = tuple(product(range(3), repeat=3))


def sub(a, b): return tuple(x-y for x,y in zip(a,b))
def dot(a, b): return sum(x*y for x,y in zip(a,b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def at(p, v, t): return tuple(sp.simplify(x+t*y) for x,y in zip(p,v))


def primitive(v):
    divisor = reduce(gcd, v, 0)
    if divisor == 0: return None
    if next(x for x in v if x) < 0: divisor = -divisor
    return tuple(x//divisor for x in v)


def supporting_lines():
    result = set()
    for p,q in combinations(POINTS,2):
        d = sub(q,p)
        result.add(tuple(i for i,x in enumerate(POINTS) if not any(cross(d,sub(x,p)))))
    return sorted(result, key=lambda row:(-len(row),row))


LINES = supporting_lines()
assert Counter(map(len,LINES)) == {2:204,3:49}
BASE = [POINTS[line[0]] for line in LINES]
DIR = [primitive(sub(POINTS[line[1]],POINTS[line[0]])) for line in LINES]
MOMENT = [cross(p,d) for p,d in zip(BASE,DIR)]
ADJ = [set() for _ in LINES]
for i,j in combinations(range(len(LINES)),2):
    n = cross(DIR[i],DIR[j])
    if any(n) and dot(n,sub(BASE[i],BASE[j])) == 0:
        ADJ[i].add(j); ADJ[j].add(i)
INCIDENCE = str(len(LINES))+'\n'+''.join(str(sum(1<<p for p in line))+' '+
    ''.join('1' if j in ADJ[i] else '0' for j in range(len(LINES)))+'\n' for i,line in enumerate(LINES))


def symmetries():
    index = {line:i for i,line in enumerate(LINES)}
    ps,ls = [],[]
    for perm,flips in product(permutations(range(3)),product(range(2),repeat=3)):
        g = [POINTS.index(tuple(2-p[j] if f else p[j] for j,f in zip(perm,flips))) for p in POINTS]
        ps.append(g); ls.append([index[tuple(sorted(g[p] for p in line))] for line in LINES])
    return ps,ls


POINT_SYM,LINE_SYM = symmetries()


def missing_reps(k):
    seen = set()
    for row in combinations(range(27),k):
        if row not in seen:
            yield row
            seen.update(tuple(sorted(g[p] for p in row)) for g in POINT_SYM)


def components(selection):
    rest = set(selection); groups = []
    while rest:
        todo = [rest.pop()]; group = []
        while todo:
            l = todo.pop(); group.append(l)
            new = rest & ADJ[l]; rest -= new; todo.extend(new)
        groups.append(tuple(sorted(group)))
    return sorted(groups,key=lambda group:(len(group),group))


@lru_cache(None)
def pinned_contacts(site):
    """All inclusion-maximal incidence patterns for a real line through this site.

    A target line not containing the site determines a plane. A connector touching
    lines in two distinct planes is pinned to their intersection. For targets in one
    plane, a generic direction meets them all. Bounding boxes are deliberately ignored.
    """
    p = POINTS[site]; planes = {}
    for l in range(len(LINES)):
        n = primitive(cross(sub(BASE[l],p),DIR[l]))
        if n is not None: planes.setdefault(n,[]).append(l)
    choices = {primitive(cross(a,b)) for a,b in combinations(planes,2)}
    choices.discard(None)
    for n,members in planes.items():
        for j in count():
            v = primitive(cross(n,(1,j,j*j)))
            if v and all(v != DIR[l] for l in members):
                choices.add(v); break
    touches = [0]*len(LINES)
    for k,v in enumerate(sorted(choices)):
        for n,members in planes.items():
            if dot(n,v) == 0:
                for l in members:
                    if DIR[l] != v: touches[l] |= 1 << k
    return len(choices),touches


def possible_contact_masks(groups,site):
    n,touches = pinned_contacts(site)
    partition = {0:(1<<n)-1}
    for i,group in enumerate(groups):
        directions = reduce(int.__or__,(touches[l] for l in group),0)
        refined = {}
        for mask,s in partition.items():
            if s & directions: refined[mask|(1<<i)] = s & directions
            if s & ~directions: refined[mask] = s & ~directions
        partition = refined
    return [m for m in partition if not any(m != k and m|k == k for k in partition)]


def parallel_obstruction(selection):
    # Three parallel lines in a plane H; six mutually parallel, noncoplanar lines
    # disjoint from H. Two connectors cannot service both groups.
    for rows in combinations(selection,3):
        i,j,k = rows; others = sorted(set(selection)-set(rows))
        if not DIR[i] == DIR[j] == DIR[k] or len({DIR[l] for l in others}) != 1: continue
        n = cross(DIR[i],sub(BASE[j],BASE[i]))
        if not any(n) or dot(n,sub(BASE[k],BASE[i])): continue
        if any(dot(n,DIR[l]) or dot(n,sub(BASE[l],BASE[i])) == 0 for l in others): continue
        a,b,*rest = others; other_normal = cross(DIR[a],sub(BASE[a],BASE[b]))
        if any(dot(other_normal,sub(BASE[l],BASE[a])) for l in rest): return True
    return False


@lru_cache(None)
def surviving_lines(targets):
    """Finite Plücker-coordinate transversals; fail if an unclassified family survives.

    The coordinates (d,m) obey d·m=0, and crossing support (e,b×e) requires
    d·(b×e)+m·e=0. A connector serving distinct components cannot coincide with
    any target. Exclude parallel and infinite lines. All calculations are exact.
    """
    parallel = {}
    for l in targets: parallel.setdefault(DIR[l],[]).append(BASE[l])
    for d,points in parallel.items():
        if len(points) < 3: continue
        n = cross(d,sub(points[1],points[0]))
        if any(dot(n,sub(p,points[0])) for p in points[2:]): return ()
    basis = sp.Matrix([MOMENT[l]+DIR[l] for l in targets]).nullspace()
    if not basis or not any(any(w[:3]) for w in basis): return ()
    if any(all(not any(cross(d,w[:3])) for w in basis) for d in parallel): return ()
    assert len(basis) <= 2, ('remaining higher-dimensional family',targets)
    candidates = []
    if len(basis) == 1:
        a = basis[0]
        if dot(a[:3],a[3:]) == 0: candidates.append(a)
    else:
        a,b = basis
        A,B,C = dot(a[:3],a[3:]),dot(a[:3],b[3:])+dot(b[:3],a[3:]),dot(b[:3],b[3:])
        assert A or B or C, ('whole projective line survives',targets)
        if C == 0:
            candidates.append(b)  # includes the point at infinity in the affine parameter t
            if B: candidates.append(a-(A/B)*b)
        elif B*B >= 4*A*C:
            disc = sp.sqrt(B*B-4*A*C)
            candidates.extend(a+t*b for t in {(-B+disc)/(2*C),(-B-disc)/(2*C)})
    return tuple(tuple(map(sp.simplify,w)) for w in candidates if any(w[:3]) and
                 all(any(map(sp.simplify,cross(d,w[:3]))) for d in parallel))


def intersection(line_a,line_b):
    p,d = line_a; q,e = line_b; n = cross(d,e); offset = sub(q,p)
    if not any(map(sp.simplify,n)) or sp.simplify(dot(n,offset)) != 0: return None
    i = next(i for i in range(3) if sp.simplify(n[i]) != 0)
    a,b = sp.simplify(cross(offset,e)[i]/n[i]), sp.simplify(cross(offset,d)[i]/n[i])
    assert at(p,d,a) == at(q,e,b)
    return a,b


def footprint(targets,w):
    d,m = w[:3],w[3:]; p = tuple(sp.simplify(x/dot(d,d)) for x in cross(d,m))
    points = list(POINTS)
    for target in targets:
        params = intersection((p,d),(BASE[target],DIR[target])); assert params is not None
        points.append(at(p,d,params[0]))
    return tuple((min(q[j] for q in points),max(q[j] for q in points)) for j in range(3))


def check_footprint(box):
    root = sp.sqrt(2); clearances = []
    for lo,hi in box:
        assert lo in (0,-root) and hi in (2,2+root)
        clearances.append(tuple(sorted((-lo,sp.simplify(hi-2)))))
    assert sorted(clearances) == [(0,root),(0,root),(root,root)]


def witness():
    r = sp.sqrt(2)
    endpoints = [((0,0,0),(0,2,2)),((1-r,0,1),(2,0,1)),((-r,-r,2),(2,2,2)),
        ((0,1,0),(2,1,2)),((0,1,2),(2,1,0)),((0,2,0),(2,0,0)),((0,2,1),(2,2,1)),
        ((1,0,0),(1,0,2)),((1,2,1-r),(1,2,2)),((2,0,2),(2,2+r,-r)),((2,2+r,-r),(-r,-r,2))]
    endpoints = [(tuple(map(sp.sympify,p)),tuple(map(sp.sympify,q))) for p,q in endpoints]
    supports = [(p,sub(q,p)) for p,q in endpoints]
    for q in POINTS:
        for p,d in supports:
            k = next(k for k in range(3) if d[k]); t = sp.simplify((q[k]-p[k])/d[k])
            if 0 <= t <= 1 and at(p,d,t) == q: break
        else: raise AssertionError(('uncovered site',q))
    graph = [set() for _ in supports]
    for i,j in combinations(range(11),2):
        p,d = supports[i]; q,e = supports[j]
        assert any(map(sp.simplify,cross(d,e))) or any(map(sp.simplify,cross(d,sub(q,p))))
        hit = intersection(supports[i],supports[j]);
        if hit is not None and all(0 <= t <= 1 for t in hit): graph[i].add(j); graph[j].add(i)
    reached = {0}; previous = None
    while previous != reached:
        previous = reached; reached = reached.union(*(graph[i] for i in reached))
    assert len(reached) == 11 and sum(map(len,graph)) == 20
    # A tree of segments with one-point pairwise contacts is a geometric tree.
    box = tuple((min(p[k] for pq in endpoints for p in pq),max(p[k] for pq in endpoints for p in pq)) for k in range(3))
    check_footprint(box)
    return box


def run(binary):
    def enumerate_covers(limit,missing=(),mode='all'):
        mask = sum(1<<p for p in missing)
        result = subprocess.run([*binary,str(limit),str(mask),mode], input=INCIDENCE,
                                capture_output=True,text=True,check=True)
        total,emitted = map(int,result.stderr.split())
        rows = result.stdout.splitlines(); assert len(rows) == emitted
        return total,(tuple(map(int,row.split())) for row in rows)

    # Coverage-minimal solutions of size 11 appear in this branch. A redundant
    # support can be dropped from the cover and reconsidered as a free connector.
    total,rows = enumerate_covers(11,mode='connected')
    assert total == 117426114 and not any(rows)
    print('All-pair-support search:',total,'cover leaves; zero connected.',flush=True)

    # Make representatives for all full 9/10-line covers, including a tenth
    # line redundant for coverage but possibly needed for geometric connection.
    seen = set(); reps = set()
    def add(row):
        key = tuple(sorted(row))
        if key in seen: return
        orbit = {tuple(sorted(g[l] for l in row)) for g in LINE_SYM}
        seen.update(orbit); reps.add(min(orbit))
    _,rows = enumerate_covers(10)
    for row in rows:
        add(row)
        if len(row) == 9:
            for l in range(len(LINES)):
                if l not in row: add(row+(l,))
    assert Counter(map(len,reps)) == {9:4,10:669}

    pairs = 0; solutions = 0
    for row in sorted(reps):
        groups = components(row)
        if len(row) == 9:
            assert len(groups)==9 and parallel_obstruction(row)
            continue
        assert len(groups)>=6
        for targets in product(*groups):
            transversals = surviving_lines(tuple(sorted(targets)))
            if transversals: pairs += 1
            for w in transversals:
                check_footprint(footprint(targets,w)); solutions += 1
    assert (pairs,solutions)==(6,12)
    print('Full 9-line covers: 4 orbits, two-connector obstruction in all. Full 10-line covers:',
          '669 orbits, 6 surviving attachment selections, 12 exact transversals.',flush=True)

    totals = {}
    for anchors,nmissing in [(9,1),(8,3),(9,2),(10,1)]:
        total = 0
        for missing in missing_reps(nmissing):
            count_rows,rows = enumerate_covers(anchors,missing)
            total += count_rows
            for row in rows:
                assert len(row) == anchors
                groups = components(row)
                if nmissing == 1:
                    n,touches = pinned_contacts(missing[0]); viable = (1<<n)-1
                    for group in groups:
                        viable &= reduce(int.__or__,(touches[l] for l in group),0)
                        if not viable: break
                    assert not viable
                else:
                    choices = [possible_contact_masks(groups,p) for p in missing]
                    assert not any(reduce(int.__or__,options,0) == (1<<len(groups))-1 for options in product(*choices))
        totals[anchors,nmissing] = total
        print(anchors,'supports and',nmissing,'uncovered sites:',total,'cover leaves, no feasible attachments.',flush=True)
    assert totals == {(9,1):0,(8,3):26,(9,2):4831,(10,1):822792}
    print('An attaining eleven-segment tree has bounding box',witness(),flush=True)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/('cover.exe' if os.name=='nt' else 'cover'))
        source = str(Path(__file__).with_name('cover.cpp').resolve())
        prefix = []
        if sys.argv[1:] == ['--wsl']:
            def linux_path(p): return subprocess.check_output(['wsl','-e','wslpath','-u',Path(p).as_posix()],text=True).strip()
            binary,source = linux_path(binary),linux_path(source); prefix = ['wsl','-e']
        else: assert not sys.argv[1:], 'The only optional argument is --wsl.'
        subprocess.run([*prefix,os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++20',source,'-o',binary],check=True)
        run([*prefix,binary])

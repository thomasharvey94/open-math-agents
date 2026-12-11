"""Independent stdlib audit of finite cases, edge symmetries, targets, and the infinite tail."""
import json
from math import comb, factorial, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def graph6_edges(code):
    assert ord(code[0]) - 63 == 10
    bits = ''.join(f'{ord(c)-63:06b}' for c in code[1:])
    pairs = [(u, v) for v in range(10) for u in range(v)]
    return sorted(pair for bit, pair in zip(bits, pairs) if bit == '1')


def families(edges):
    # A deleted set disconnects the graph exactly if it contains a full cut.
    bad = bytearray(1 << 15)
    for side in range(1, 1023, 2):
        mask = sum(1 << i for i, (u, v) in enumerate(edges) if ((side >> u) ^ (side >> v)) & 1)
        bad[mask] = 1
    for i in range(15):
        b = 1 << i
        for low in range(0, 1 << 15, 2*b):
            for j in range(low, low+b):
                bad[j+b] |= bad[j]
    return {k: [tuple(i for i in range(15) if mask >> i & 1)
                for mask in range(1 << 15) if mask.bit_count() == k and not bad[mask]]
            for k in (4, 5, 6)}


def reachable_edges(edges, owner):
    # Backtrack over graph embeddings, matching both present and absent edges.
    edge_set = set(edges)
    left, right = edges[owner]
    order = [left, right] + [i for i in range(10) if i not in (left, right)]
    reached = set()
    def extend(images):
        if len(images) == 10:
            reached.add(tuple(sorted(images[:2])))
            return
        x = order[len(images)]
        for y in range(10):
            if y not in images and all((tuple(sorted((v, x))) in edge_set) ==
                                       (tuple(sorted((u, y))) in edge_set)
                                       for v, u in zip(order, images)):
                extend(images + [y])
    extend([])
    return reached


def gradient(terms, point):
    partial = [0]*15
    for term in terms:
        for i in term:
            partial[i] += prod(point[j] for j in term if j != i)
    value = sum(prod(point[j] for j in term) for term in terms)
    return value, partial


def main():
    jobs = [list(map(int, l.split())) for l in (HERE/'jobs.txt').read_text().splitlines()]
    logged = [list(map(int, l.split())) for l in (HERE/'finite-output.txt').read_text().splitlines()]
    assert len(jobs) == len(logged) == 458
    assert all(len(s) == 8 and s[:5] == j[:5] and s[5] == 1 and 0 < s[7] <= s[6]
               for j, s in zip(jobs, logged))
    catalog = (HERE.parent/'dec11-petersen-density/cubic10.g6').read_text().splitlines()
    points = json.loads((HERE.parent/'dec11-petersen-other/improved.json').read_text())
    templates = {int(r): set(s) for r, s in json.loads((HERE/'templates.json').read_text()).items()}
    pet = sorted({tuple(sorted((i, (i+1)%5))) for i in range(5)} |
                 {tuple(sorted((5+i, 5+(i+2)%5))) for i in range(5)} |
                 {(i, 5+i) for i in range(5)})
    pterms = families(pet)
    co = {(k, r): [sum(comb(len(set(term) & chosen), i) for term in pterms[k])
                    for i in range(k+1)]
          for r, chosen in templates.items() for k in (4, 5, 6)}
    def target(k, r, q):
        return sum(n*q**(k-i) for i, n in enumerate(co[k,r]))
    done = set()
    for kernel, key in enumerate(catalog):
        if key not in points:
            assert all(job[0] != kernel for job in jobs)
            continue
        edges = graph6_edges(key)
        assert len(edges) == 15
        terms = families(edges)
        checked_owners = set()
        for job in (j for j in jobs if j[0] == kernel):
            _, k, q, r, baseline = job[:5]
            assert target(k,r,q) == baseline
            assert list(zip(job[5:35:2], job[6:35:2])) == edges
            owners = tuple(job[36:])
            assert job[35] == len(owners)
            if owners not in checked_owners:
                parts = [reachable_edges(edges, e) for e in owners]
                assert set.union(*parts) == set(edges)
                assert sum(map(len, parts)) == len(edges)
                checked_owners.add(owners)
            entry = (kernel,k,q,r)
            assert entry not in done
            done.add(entry)
            # kV plus the absolute sum of all sorted-greedy corrections.
            m = 15*q + r
            assert 3*(15*m)**k < factorial(k-1)*2**63
        for k in (4,5,6):
            point = points[key][str(k)]
            assert len(point) == 15 and min(point) > 0
            v, grad = gradient(terms[k], point)
            assert k*v == sum(a*b for a,b in zip(grad,point))
            den = k**k * v**(k-1)
            for r in range(2,14):
                def gap(q):
                    return den*target(k,r,q) - ((15*q+r)*max(grad))**k
                for q in range(1,8):
                    assert (kernel,k,q,r) in done or gap(q)>0
                # Positive forward differences at 8 certify all integer q >= 8.
                seq = [gap(q) for q in range(8,9+k)]
                while seq:
                    assert seq[0] > 0
                    seq = [b-a for a,b in zip(seq,seq[1:])]
    assert len(points)==13 and len(done)==458
    print(f'{len(done)} comparisons, {sum(j[35] for j in jobs)} edge representatives, '
          f'{sum(s[6] for s in logged)} nodes, {sum(s[7] for s in logged)} certified nodes')
    print('Independent graph cuts, targets, orbit completeness, integer range and all omitted sizes passed.')


if __name__ == '__main__':
    main()

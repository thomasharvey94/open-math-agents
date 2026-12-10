"""Run from this directory: python replay.py. Compares independent exact searches."""
from collections import Counter
from itertools import product, islice
from traffic import Traffic, explanations, lifts


def key(routes):
    return tuple(sorted(routes.items()))


def brute(model):
    """Independent route-first search over multiplicities, without transition matrices."""
    cells = Counter({(t,a):n for t,row in enumerate(model.snapshots) for a,n in row.items()})
    types = []
    def paths(s,t,p):
        types.append((s,p))
        if t+1 < len(model.snapshots):
            for b in model.snapshots[t+1]:
                if p[-1] == b or model.roads[p[-1]][1] == model.roads[b][0]:
                    paths(s,t+1,(*p,b))
    for t,a in cells:
        paths(t,t,(a,))
    last = {}
    for j,(s,p) in enumerate(types):
        for k,a in enumerate(p):
            last[s+k,a] = j
    def rec(j, counts):
        if j == len(types):
            if all(x == 0 for x in cells.values()):
                yield key(counts)
            return
        s,p = types[j]
        occupied = [(s+k,a) for k,a in enumerate(p)]
        for n in range(1+min(cells[q] for q in occupied)):
            if n:
                for q in occupied:
                    cells[q] -= n
                counts[s,p] = n
            if all(cells[q] == 0 or last[q] > j for q in occupied):
                yield from rec(j+1, counts)
            if n:
                for q in occupied:
                    cells[q] += n
                del counts[s,p]
    return set(rec(0,Counter()))


def audit_routes(model, routes):
    count = Counter()
    price = 0
    for (t,p), n in routes.items():
        assert n > 0 and p
        assert all(a == b or model.roads[a][1] == model.roads[b][0] for a,b in zip(p,p[1:]))
        price += n * (model.start(t,p[0]) + model.stop(t+len(p)-1,p[-1]))
        for j,a in enumerate(p):
            count[t+j,a] += n
            if j:
                price += n * model.move(t+j-1,p[j-1],a)
    assert count == Counter({(t,a):n for t,row in enumerate(model.snapshots) for a,n in row.items()})
    return price


def audit_cert(model):
    saved = 0
    for t,(value, flow, L, R) in enumerate(model.trip_certificates()):
        left,right = model.snapshots[t:t+2]
        support = {(a,b) for a in left for b in right if a == b or model.roads[a][1] == model.roads[b][0]}
        assert set(flow) <= support and all(type(x) is int and x>0 for x in flow.values())
        assert all(sum(v for (i,_),v in flow.items() if i == a) <= n for a,n in left.items())
        assert all(sum(v for (_,i),v in flow.items() if i == b) <= n for b,n in right.items())
        assert all(a in L or b in R for a,b in support)
        assert value == sum(flow.values()) == sum(left[a] for a in L) + sum(right[b] for b in R)
        saved += value
    return sum(sum(row.values()) for row in model.snapshots)-saved


def audit_prices(model):
    score, plan = next(model.ranked())
    dual = 0
    for t,(alpha,beta) in enumerate(model.price_certificates(plan)):
        left,right = model.snapshots[t:t+2]
        assert all(x >= 0 for x in [*alpha.values(),*beta.values()])
        for a in left:
            for b in right:
                if a == b or model.roads[a][1] == model.roads[b][0]:
                    assert alpha[a]+beta[b] >= model.start(t+1,b)+model.stop(t,a)-model.move(t,a,b)
        dual += sum(n*alpha[a] for a,n in left.items())+sum(n*beta[b] for b,n in right.items())
    assert model.baseline-dual == score
    return score


def exhaustive():
    count = runs = 0
    for roads in ({'a':(0,1),'b':(1,2)}, {'a':(0,1),'b':(1,0)}):
        for cells in product(range(2), repeat=6):
            rows = [dict(zip(roads,cells[i:i+2])) for i in (0,2,4)]
            model = Traffic(roads,rows,start=lambda t,a:2+t+(a=='b'),stop=lambda t,a:1-t,
                            move=lambda t,a,b: 2*(a==b)-t)
            seen, scores = set(), []
            for score, routes in explanations(model):
                r = key(routes)
                assert r not in seen and audit_routes(model,routes) == score
                seen.add(r)
                scores.append(score)
            assert scores == sorted(scores)
            assert seen == brute(model)
            assert audit_cert(model) == min(sum(n for _,n in r) for r in seen)
            assert audit_prices(model) == min(scores)
            count += len(seen)
            runs += 1
    print(f"{runs} full instances, {count} route multisets, all ranks and cut values checked")


def examples():
    roads = {'A':('west','j0'),'B':('north','j0'),'M':('j0','j1'),
             'C':('j1','east'),'D':('j1','south'),'U':('elsewhere','far')}
    rows = [{'A':1,'B':1},{'M':2},{'C':1,'D':1}]
    m = Traffic(roads,rows)
    best, plan = next(m.ranked())
    options = list(lifts(m,plan))
    assert best == audit_cert(m) == 2 and len(options) == 2
    assert set(map(key,options)) == {key(Counter({(0,('A','M','C')):1,(0,('B','M','D')):1})),
                                   key(Counter({(0,('A','M','D')):1,(0,('B','M','C')):1}))}
    print("Unique minimum aggregate, two optimal OD assignments:", *map(key, options))
    m = Traffic(roads,[{'A':4,'B':3},{'M':5,'U':3},{'C':2,'D':2,'U':3}])
    minimum = audit_cert(m)
    assert minimum == 10
    print(f"Counts 7,8,7; exact minimum {minimum}; boundary certificates", m.trip_certificates())
    # Large counts do not require cloning vehicles, including when generating a lift.
    big = Traffic(roads,[{'A':10**7,'B':10**7},{'M':2*10**7},{'C':10**7,'D':10**7}])
    score,vector = next(big.ranked())
    examples = list(islice(lifts(big,vector),3))
    assert score == 2*10**7 and len(examples) == 3
    assert len(set(map(key,examples))) == 3 and all(audit_routes(big,r) == score for r in examples)
    print("20 million simultaneous trips, first three compressed OD scenarios replayed")
    # Test a preference that deliberately splits a feasible continuation.
    rows = [{'A':2},{'A':1,'M':1}]
    weighted = Traffic(roads,rows,start=lambda t,a:3,stop=lambda t,a:1,
                       move=lambda t,a,b:6 if a==b else 1)
    ordered = list(explanations(weighted))
    assert [s for s,_ in ordered] == [13,15,16,18]
    assert audit_prices(weighted) == 13
    assert set(key(r) for _,r in ordered) == brute(weighted)
    assert all(audit_routes(weighted,r) == s for s,r in ordered)
    print("Travel/dwell preference, all four exact scores:", [s for s,_ in ordered])
    for snapshots in ([],[{}],[{},{}],[{'A':2},{},{'A':3}]):
        trivial = Traffic(roads,snapshots)
        assert next(trivial.ranked())[0] == audit_cert(trivial)
        assert len(list(explanations(trivial))) == 1


def street_grid():
    # Five-by-five intersections, 80 named directed segments, six full snapshots.
    roads = {}
    for i,j in product(range(5),repeat=2):
        for di,dj in ((1,0),(-1,0),(0,1),(0,-1)):
            u,v = i+di,j+dj
            if 0 <= u < 5 and 0 <= v < 5:
                roads[f"{i}{j}>{u}{v}"] = ((i,j),(u,v))
    snapshots = [{a:1+((i*13+t*7+i*t)%8) for i,a in enumerate(roads)} for t in range(6)]
    grid = Traffic(roads,snapshots,start=lambda t,a:5,stop=lambda t,a:2,
                   move=lambda t,a,b:2 if a==b else 1+4*(roads[a][0] == roads[b][1]))
    score,plan = next(grid.ranked())
    witness = next(lifts(grid,plan))
    assert audit_routes(grid,witness) == audit_prices(grid) == score
    print(f"Synthetic grid: {len(roads)} edges, {len(grid.arcs)} time-indexed choices,"
          f" {sum(sum(x.values()) for x in snapshots)} slots; one best scenario"
          f" contains {witness.total()} trips, price {score}, certified minimum trips {audit_cert(grid)}")


if __name__ == '__main__':
    exhaustive()
    examples()
    street_grid()

"""A second approach checks certificates against all scenario combinations."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import sys

from maintenance_risk import Model, read, solve, verify


def reference(model, a, b=None):
    """Exhaust all joint states. Optionally compare two jobs under the same law."""
    from scipy.optimize import linprog
    def bad(work, hits):
        reached = {model.sites[0]}
        for _ in model.sites:
            for k, (u, v) in model.links.items():
                if k not in hits and k not in work and (u in reached or v in reached):
                    reached.update([u, v])
        return len(reached) < len(model.sites)
    cols, obj = [], []
    n = len(model.q)
    for mask in range(1 << n):
        bits = [(mask >> i) & 1 for i in range(n)]
        cols.append(bits)
        hits = set().union(*(model.hits[i] for i in range(n) if bits[i]))
        obj.append(-int(bad(a, hits)) + (int(bad(b, hits)) if b is not None else 0))
    data = dict(A_ub=list(zip(*cols)), b_ub=list(map(float, model.q))) if n else {}
    answer = linprog(obj, A_eq=[[1]*len(cols)], b_eq=[1], method="highs", **data)
    assert answer.success, answer.message
    return -answer.fun


def sample(rng, n=None, r=None):
    n = n or rng.randrange(2, 8)
    sites = [str(i) for i in range(n)]
    links = {str(i): [str(i), str(rng.randrange(i))] for i in range(1,n)}
    for _ in range(rng.randrange(1,7)):
        links[str(len(links)+1)] = rng.choices(sites, k=2)
    def hits():
        return rng.sample(list(links), rng.randrange(1, min(4, len(links))+1))
    events = {f"event {i}": {"links": hits(), "upper": rng.choice(
        [0, 1, "1/1000", "1/200", "1/8", "1/5", "2/3", "0.46"])}
        for i in range(rng.randrange(9) if r is None else r)}
    plans = {f"Job {i}": hits() for i in range(3)}
    return dict(sites=sites, links=links, plans=plans, events=events)


def reject(f, *args):
    try:
        f(*args)
    except (ValueError, ZeroDivisionError):
        return
    raise AssertionError("Invalid input was accepted")


def test():
    here = Path(__file__).parent
    demo = read(here/"maintenance-example.json")
    model = Model(demo)
    report = solve(model)
    assert report == read(here/"maintenance-results.json")
    verify(model, report)
    compare = solve(model, True)
    assert compare == read(here/"maintenance-comparisons.json")
    verify(model, compare, True)
    assert compare["Work on NE"]["Work on SW"]["worst_excess"] == "1/5000"
    corrupt = deepcopy(compare)
    corrupt["Work on NE"].pop("Both diagonals")
    reject(verify,model,corrupt,True)
    assert [Q(v["worst_disconnect"]) for v in report.values()] == [
        Q(i,10000) for i in (3,33,13,3,3,42)]
    for cap in ("-1/9", "3/2", True, "1/0", "nan"):
        d = deepcopy(demo)
        d["events"]["Common duct"]["upper"] = cap
        reject(Model,d)
    for change in ({"plans":{"Bad":["?"]}}, {"plans":{"Baseline":[]}}, {"links":{}},
                   {"sites":["a","a"]}, {"events":None}):
        reject(Model, {**demo, **change})
    for k, v in (("worst_disconnect","0"),("base_price","-1"),("adverse",[]),
                 ("prices",{}),("adverse",[{"events":[], "mass":"3/10000"}])):
        bad = deepcopy(report)
        bad["Baseline"][k] = v
        reject(verify,model,bad)
    # Equal price total but invalid cover. Equal mass but invalid marginals.
    bad = deepcopy(report)
    bad["Baseline"]["prices"]["ES fault"] = "0"
    bad["Baseline"]["prices"]["WN fault"] = "1"
    reject(verify,model,bad)
    bad = deepcopy(report)
    bad["Baseline"]["adverse"] = [{"mass":"3/10000","events":["Common duct","NS fault"]}]
    reject(verify,model,bad)
    # Three parallel paths, each individually lost to two of the three events.
    # All event pairs disconnect, hence optimal half-prices.
    tri = Model({"sites":["a","b"], "links":{x:["a","b"] for x in "ABC"},
        "events":{k:{"links":list(v),"upper":"1/5"} for k,v in
                  zip("xyz",combinations("ABC",2))}, "plans":{}})
    r = solve(tri)
    verify(tri,r)
    assert r["Baseline"]["worst_disconnect"] == "3/10"
    assert set(r["Baseline"]["prices"].values()) == {"1/2"}
    rng = Random(815169)
    count = states = pairs = 0
    for i in range(250):
        m = Model(sample(rng))
        r = solve(m)
        verify(m,r)
        for label, a in m.plans.items():
            v = Q(r[label]["worst_disconnect"])
            assert v >= Q(r["Baseline"]["worst_disconnect"])
            if "--reference" in sys.argv:
                assert abs(float(v)-reference(m,a)) < 1e-8
            count += 1
            states += 1 << len(m.events)
        valid = [k for k, down in m.plans.items() if k != "Baseline" and m.connected(down)]
        if len(valid) >= 2:
            m.plans = {k:v for k,v in m.plans.items() if k in valid or k == "Baseline"}
            d = solve(m, True)
            verify(m,d,True)
            for a, comparisons in d.items():
                for b, cert in comparisons.items():
                    v = Q(cert["worst_excess"])
                    assert 0 <= v <= Q(r[a]["worst_disconnect"])
                    if "--reference" in sys.argv:
                        assert abs(float(v)-reference(m,m.plans[a],m.plans[b])) < 1e-8
                    pairs += 1
    print(f"{count} random plans verified, {states} possible scenario-plan pairs")
    print(f"{pairs} directed comparisons verified")
    if "--reference" in sys.argv:
        print("All matched exhaustive joint-law linear programs within 1e-8")


if __name__ == "__main__":
    test()

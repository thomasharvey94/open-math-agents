"""Cross-check all small states by direct graph traversal, then exercise long chains."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random
from check_bridge import flood
from outage_core import analyze, benchmark, ceiling, independent, signatures, threshold_pass, triple_ceiling


def check(data):
    n, links = data["sites"], data["links"]
    sig = signatures(n, links)
    out = analyze(dict(data, p="1/2"))
    profile = [0]*7
    for k in range(len(links)+1):
        for D in combinations(links, k):
            ok = flood(n, links, set(D))
            assert ok == independent(sig[i] for i in D)
            if ok:
                profile[k] += 1
    assert profile == out["connected_counts"]
    assert Q(out["availability_exact"]) == Q(sum(profile), 1 << len(links))
    assert out["bridges"] == [i for i in links if not flood(n, links, {i})]
    if n >= 10:
        assert profile[2] <= ceiling(n+5)
    return 1 << len(links)


def main():
    rng = Random(80005)
    cases = [benchmark(10), benchmark(11)]
    for n in range(1, 11):
        for _ in range(5):
            edges = [(v, rng.randrange(v)) for v in range(1, n)]
            edges.extend((rng.randrange(n), rng.randrange(n)) for _ in range(6))
            rng.shuffle(edges)
            cases.append({"sites": n, "links": dict(zip(map(str, range(n+5)), edges))})
    count = sum(map(check, cases))
    print(f"{len(cases)} exhaustive networks, {count:,} failure states")
    for n in (10, 11, 19, 25, 33, 38, 55, 145, 14995, 100000):
        g = benchmark(n)
        out = analyze(g)
        c = out["connected_counts"]
        assert c[2] == ceiling(n+5)
        if (n+5)%15 == 0:
            q = (n+5)//15
            assert c == [v*q**k for k, v in enumerate((1,15,105,445,1230,2172,2000))]
        assert all(c[i] <= comb(n+5, i) for i in range(7))
    for q in (1, 2, 17):
        for r in range(15):
            m = 15*q+r
            spread = analyze(benchmark(m-5, spread=True))
            assert spread["shortfall"] == spread["triple_shortfall"] == 0
            assert spread["connected_counts"][3] == triple_ceiling(m)
    print("All 15 remainders passed for q = 1, 2 and 17")
    g = benchmark(33)
    g.update(p="0.9993", outages=[["0.0", "0.1"], ["0.0", "1.0"]])
    example = analyze(g)
    assert [v["connected"] for v in example["outages"]] == [False, True]
    c = example["connected_counts"]
    assert c == [1,38,672,7180,49945,221594,511500]
    assert threshold_pass(c, 38, Q("0.9993"))
    assert not threshold_pass(c, 38, Q("0.999"))
    assert example["beats_every_design_with_fewer_good_pairs"] == "certified"
    assert example["beats_every_pair_tie_with_fewer_good_triples"] == "inconclusive"
    assert threshold_pass(c, 38, Q("0.99996"), 3)
    # Concentrating the same eight longer corridors costs thirteen safe triples.
    poor = benchmark(33)
    for i in range(5, 8):
        links = poor["links"]
        start, end = links.pop(f"{i}.2")
        links[f"{i}.1"] = (links[f"{i}.1"][0], end)
        a, b = links[f"{i+5}.1"]
        links[f"{i+5}.1"] = (a, start)
        links[f"{i+5}.2"] = (start, b)
    worse = analyze(poor)
    assert worse["shortfall"] == 0 and worse["triple_shortfall"] == 13
    print("33-site example", c, example["availability_decimal"])
    print("Benchmarks through 100,000 sites passed")


if __name__ == "__main__":
    main()

"""Exact all-site risk bounds under overlapping failures. Python 3.10+, no dependencies."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


def unique(items):
    obj = dict(items)
    require(len(obj) == len(items), "Repeated JSON field")
    return obj


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique,
                      parse_float=str)


def number(x):
    require(type(x) in (str, int), "Expected a number or fraction")
    return Q(x)


def names(xs):
    return isinstance(xs, (list, dict)) and all(type(x) is str and x.strip() for x in xs)


def subset(xs, universe):
    require(type(xs) is list and names(xs) and len(set(xs)) == len(xs) and
            set(xs) <= set(universe), "Unknown or repeated name in list")
    return frozenset(xs)


class Model:
    def __init__(self, obj):
        require(type(obj) is dict and set(obj) == {"sites", "links", "events", "plans"},
                "Expected sites, links, events and plans")
        sites, links, events, plans = (obj[k] for k in ("sites", "links", "events", "plans"))
        require(type(sites) is list and names(sites) and len(set(sites)) == len(sites)
                and len(sites) >= 2, "Name at least two distinct sites")
        require(all(type(x) is dict and names(x) for x in (links, events, plans)),
                "Supply named links, events and plans")
        require("Baseline" not in plans, "Baseline is reserved for no planned work")
        require(len(events) <= 18, "Exact calculator supports at most 18 events")
        self.sites = tuple(sites)
        self.links = {}
        for k, pair in links.items():
            require(type(pair) is list and names(pair) and len(pair) == 2 and
                    set(pair) <= set(sites), f"Invalid endpoints for {k}")
            self.links[k] = tuple(pair)
        self.events = tuple(events)
        self.q, self.hits = [], []
        for k, record in events.items():
            require(type(record) is dict and set(record) == {"upper", "links"},
                    f"Expected upper and links for {k}")
            q = number(record["upper"])
            require(0 <= q <= 1, "Probability cap outside [0,1]")
            self.q.append(q)
            self.hits.append(subset(record["links"], links))
        self.plans = {"Baseline": frozenset(), **{k: subset(v, links) for k, v in plans.items()}}
        require(self.connected(set()), "All sites must be connected before maintenance")

    def connected(self, down):
        parent = {i: i for i in self.sites}
        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        left = len(parent) - 1
        for k, (u, v) in self.links.items():
            if k not in down:
                a, b = find(u), find(v)
                if a != b:
                    parent[a] = b
                    left -= 1
                    if not left:
                        return True
        return False

    def minimal_cuts(self, work):
        """A branch ends once disconnected, or if no continuation can disconnect."""
        n = len(self.events)
        tail = [frozenset()] * (n + 1)
        for i in reversed(range(n)):
            tail[i] = tail[i+1] | self.hits[i]
        def walk(i, down, selected):
            if not self.connected(down):
                if all(self.connected(work.union(*(self.hits[k] for k in selected if k != j)))
                       for j in selected):
                    yield selected
                return
            if i == n or self.connected(down | tail[i]):
                return
            yield from walk(i+1, down, selected)
            if self.hits[i] - down:
                yield from walk(i+1, down | self.hits[i], selected + (i,))
        return list(walk(0, work, ()))


def packing(cuts, caps):
    """Maximise bad mass subject to the total and each marginal cap.

    A small revised simplex method with Bland's rule. Keep just B^-1 and
    B^-1 rhs. Columns of the original matrix consist entirely of zeros and ones.
    """
    rows = len(caps)+1
    cols = [tuple([0]+[i+1 for i in cut]) for cut in cuts] + [(i,) for i in range(rows)]
    count = len(cuts)
    basis = list(range(count, count+rows))
    inv = [[Q(i == j) for j in range(rows)] for i in range(rows)]
    rhs = [Q(1), *caps]
    while True:
        price = [sum((inv[i][j] for i, k in enumerate(basis) if k < count), Q())
                 for j in range(rows)]
        enter = next((k for k, col in enumerate(cols) if
                      sum(price[j] for j in col) < int(k < count)), None)
        if enter is None:
            return {cuts[k]: rhs[i] for i, k in enumerate(basis) if k < count and rhs[i]}, price
        step = [sum(row[j] for j in cols[enter]) for row in inv]
        _, _, pivot = min((rhs[i]/d, basis[i], i) for i, d in enumerate(step) if d > 0)
        basis[pivot] = enter
        rhs[pivot] /= step[pivot]
        inv[pivot] = [x/step[pivot] for x in inv[pivot]]
        for i, d in enumerate(step):
            if i != pivot and d:
                rhs[i] -= d*rhs[pivot]
                inv[i] = [x-d*y for x, y in zip(inv[i], inv[pivot])]


def solve(model, compare=False):
    result = {}
    if compare:
        require(len(model.plans) > 2, "Choose two or more jobs for comparison")
        require(all(model.connected(d) for d in model.plans.values()),
                "Remove jobs that disconnect the network even without a fault")
    for label, work in model.plans.items():
        if compare and label == "Baseline":
            continue
        cuts = model.minimal_cuts(work)
        if not compare:
            result[label] = certificate(model, cuts)
            continue
        result[label] = {}
        for other, ref in model.plans.items():
            if other == "Baseline" or other == label:
                continue
            # Taking a subset cannot disconnect a previously working reference.
            witness = [cut for cut in cuts if
                       model.connected(ref.union(*(model.hits[i] for i in cut)))]
            result[label][other] = certificate(model, witness, "worst_excess")
    return result


def certificate(model, cuts, field="worst_disconnect"):
    weights, prices = packing(cuts, model.q)
    return {
        field: str(sum(weights.values(), Q())),
        "base_price": str(prices[0]),
        "prices": dict(zip(model.events, map(str, prices[1:]))),
        "adverse": [{"events": [model.events[i] for i in cut], "mass": str(mass)}
                    for cut, mass in weights.items()],
    }


def verify(model, report, compare=False):
    """Check every plan without trusting cut enumeration, union-find or simplex."""
    menu = set(model.plans) - ({"Baseline"} if compare else set())
    require(type(report) is dict and set(report) == menu, "Plan list mismatch")
    def connected(down):
        adj = {i: [] for i in model.sites}
        for k, (u, v) in model.links.items():
            if k not in down:
                adj[u].append(v)
                adj[v].append(u)
        seen, stack = {model.sites[0]}, [model.sites[0]]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    seen.add(v)
        return len(seen) == len(model.sites)

    if compare:
        require(len(menu) >= 2 and all(connected(model.plans[k]) for k in menu),
                "Need at least two jobs that each leave a connected network")
        for k in menu:
            require(type(report[k]) is dict and set(report[k]) == menu - {k},
                    "Comparator list mismatch")
    field = "worst_excess" if compare else "worst_disconnect"
    pairs = ((k, j) for k in menu for j in (menu - {k} if compare else [None]))
    for label, other in pairs:
        work = model.plans[label]
        ref = model.plans[other] if compare else None
        rec = report[label][other] if compare else report[label]
        require(type(rec) is dict and set(rec) ==
                {field, "prices", "base_price", "adverse"}, "Bad report fields")
        require(type(rec["prices"]) is dict and set(rec["prices"]) == set(model.events),
                "Price list mismatch")
        c = [number(rec["prices"][i]) for i in model.events]
        b, value = number(rec["base_price"]), number(rec[field])
        require(b >= 0 and all(x >= 0 for x in c), "Negative price")
        require(b + sum(x*y for x, y in zip(c, model.q)) == value, "Price total mismatch")
        order = sorted(range(len(c)), key=lambda i: -c[i])
        def check(i, down, spent):
            if spent >= 1:
                return
            # If even every remaining hit is harmless, all extensions are safe.
            if connected(work.union(down, *(model.hits[k] for k in order[i:]))):
                return
            if compare and not connected(ref | down):
                return
            require(i < len(c), "Uncovered disconnected scenario")
            j = order[i]
            check(i+1, down, spent)
            check(i+1, down | model.hits[j], spent+c[j])
        check(0, frozenset(), b)

        total, marginal = Q(), [Q() for _ in c]
        require(type(rec["adverse"]) is list, "Expected a scenario list")
        for item in rec["adverse"]:
            require(type(item) is dict and set(item) == {"mass", "events"}, "Bad scenario")
            mass = number(item["mass"])
            require(mass > 0, "Nonpositive mass")
            total += mass
            down = set()
            for e in subset(item["events"], model.events):
                i = model.events.index(e)
                marginal[i] += mass
                down.update(model.hits[i])
            require(not connected(work | down), "Witness did not disconnect the network")
            if compare:
                require(connected(ref | down), "Comparison job also disconnected")
        require(total == value and 0 <= value <= 1, "Mass mismatch")
        require(all(x <= y for x, y in zip(marginal, model.q)), "Event cap exceeded")
        require(total == 1 or connected(work), "Leftover no-event state also fails")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="Worst excess loss over other listed jobs under one common law")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", type=Path, help="Write exact certificates to a new JSON file")
    group.add_argument("--verify", type=Path, help="Check existing certificates without solving")
    args = parser.parse_args()
    model = Model(read(args.model))
    report = read(args.verify) if args.verify else solve(model, args.compare)
    verify(model, report, args.compare)
    if args.save:
        with args.save.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
    if args.compare:
        print("Verified worst excess over the best other job under the same joint law")
        def worst(k):
            return max((number(rec["worst_excess"]), j) for j, rec in report[k].items())
        for k in sorted(report, key=worst):
            v, other = worst(k)
            print(f"{k}: {v}  (about {float(v)*100:.6f} percentage points vs {other})")
        return
    print("Verified worst-case probability of losing all-site connectivity")
    for k in sorted(model.plans, key=lambda k: number(report[k]["worst_disconnect"])):
        v = number(report[k]["worst_disconnect"])
        print(f"{k}: {v}  (approximately {float(v):.6%})")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, ZeroDivisionError) as exc:
        sys.exit(str(exc))

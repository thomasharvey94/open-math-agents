"""Least-cost robust resampling along a survey route, with rational certificates.

Each proposed check has its own location window, upper cap and nonnegative
cost. A separate fault budget counts follow-up caps that may fail. The site
choices are fixed in advance. All successful readings are upper bounds.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import sys

from planning import bands, _trials
from transect import Route, Witness, check, rational


@dataclass(frozen=True)
class Offer:
    name: str
    left: Q
    right: Q
    cap: Q
    cost: Q

    def interval(self, route, height):
        radius = (height - self.cap) / route.rate
        return self.right - radius, self.left + radius

    def far(self, x):
        return self.left if x-self.left >= self.right-x else self.right


@dataclass(frozen=True)
class Problem:
    route: Route
    height: Q
    faults: int
    lost: int
    offers: tuple[Offer, ...]

    def __post_init__(self):
        check(type(self.lost) is int and self.lost >= 0, "Invalid loss count")
        check(type(self.faults) is int and self.faults >= 0, "Invalid original fault count")
        check(rational(self.height) >= 0, "Invalid threshold")
        check(len(set(o.name for o in self.offers)) == len(self.offers), "Use unique check names")
        for o in self.offers:
            check(isinstance(o.name, str) and o.name.strip(), "Supply a name for each check")
            check(0 <= rational(o.left) <= rational(o.right) <= self.route.length,
                  "Check location window is outside route")
            check(rational(o.cap) >= 0 and rational(o.cost) >= 0, "Invalid cost or cap")

    def geometry(self):
        """Return the finite sites to test and each offer's covered index range."""
        possible = bands(self.route, self.height, self.faults)
        boundaries = {x for pair in possible for x in pair}
        span = {o.name:o.interval(self.route,self.height) for o in self.offers}
        boundaries.update(x for pair in span.values() for x in pair)
        ordered = sorted(boundaries)
        boundaries.update((a+b)/2 for a,b in zip(ordered,ordered[1:]))
        points = sorted(x for x in boundaries if any(a<=x<=b for a,b in possible))
        cover = {}
        for key,(left,right) in span.items():
            indices = [i for i,x in enumerate(points) if left<x<right]
            if indices:
                cover[key] = (indices[0],indices[-1]+1)
        return points, cover


@dataclass(frozen=True)
class Plan:
    chosen: tuple[str,...]
    cost: Q
    weights: tuple[Q,...]

    def verify(self, prob):
        """Check feasibility and prove that no cheaper plan works, without flow."""
        points, cover = prob.geometry()
        fees = {o.name:o.cost for o in prob.offers}
        required = 1 + prob.lost
        check(len(set(self.chosen))==len(self.chosen) and set(self.chosen)<=set(fees),
              "Invalid selection")
        check(sum(fees[name] for name in self.chosen)==self.cost, "Wrong price")
        check(len(points)==len(self.weights) and all(w>=0 for w in self.weights),
              "Invalid weights")
        for i in range(len(points)):
            check(sum(a<=i<b and name in self.chosen for name,(a,b) in cover.items())>=required,
                  "Insufficient coverage")
        rebate = sum(max(0,sum(self.weights[a:b])-fees[name]) for name,(a,b) in cover.items())
        lower = required*sum(self.weights)-rebate
        check(self.cost==lower, "Optimality gap")
        return True


@dataclass(frozen=True)
class Impossible:
    peak: Witness

    def verify(self, prob):
        """Exhibit a possible peak even if all checks are purchased."""
        self.peak.verify(prob.route,prob.height,prob.faults)
        losses = sum(self.peak.field(prob.route,o.far(self.peak.location))>o.cap
                     for o in prob.offers)
        check(losses<=prob.lost, "Too many second-round failures for this witness")
        return True


def _paths(size, edges, source):
    """Bellman-Ford with exact costs. None adds a zero-cost super-source."""
    dist = [Q(0) if source is None or i==source else None for i in range(size)]
    parent = {}
    for _ in range(size):
        changed = False
        for a,b,c,index,delta in edges:
            if dist[a] is not None and (dist[b] is None or dist[b]>dist[a]+c):
                dist[b],parent[b] = dist[a]+c,(a,index,delta)
                changed = True
        if not changed:
            return dist,parent
    raise ArithmeticError("Unexpected negative residual cycle")


def design(prob):
    points, cover = prob.geometry()
    required = prob.lost+1
    n = len(points)
    for i,x in enumerate(points):
        if sum(a<=i<b for a,b in cover.values()) < required:
            answer = Impossible(_trials(prob.route,prob.height,prob.faults,x,x))
            answer.verify(prob)
            return answer
    if not n:
        return Plan((),Q(0),())
    # Each selected interval carries one unit forward. Zero-cost reverse
    # steps turn excess coverage into circulation. Net flow at every cut
    # has to equal the requested multiplicity.
    fees = {o.name:o.cost for o in prob.offers}
    arcs = [(a,b,fees[name],1) for name,(a,b) in cover.items()]
    arcs.extend((i+1,i,Q(0),len(cover)+1) for i in range(n))
    flow = [0]*len(arcs)

    def residual():
        for j,(a,b,c,capacity) in enumerate(arcs):
            if flow[j]<capacity:
                yield a,b,c,j,1
            if flow[j]:
                yield b,a,-c,j,-1

    for _ in range(required):
        _,parent = _paths(n+1,list(residual()),0)
        node = n
        for _ in range(n):
            if node==0:
                break
            prev,j,direction = parent[node]
            flow[j] += direction
            node = prev
        check(node==0,"No path from source")
    potential,_ = _paths(n+1,list(residual()),None)
    weights = tuple(potential[i+1]-potential[i] for i in range(n))
    chosen = tuple(name for j,name in enumerate(cover) if flow[j])
    result = Plan(chosen,sum((fees[name] for name in chosen),Q(0)),weights)
    result.verify(prob)
    return result


def load(record):
    """Convert each timestamped cap to a cap at one common reference time."""
    drift = rational(record.get("drift",0))
    check(drift>=0,"Rate of change must be nonnegative")
    def corrected(cap,hours):
        cap,hours = rational(cap),rational(hours)
        check(cap>=0 and hours>=0,"Caps and absolute time offsets must be nonnegative")
        return cap+drift*hours
    data = dict(record["survey"])
    raw = data["caps"]
    ages = data.pop("hours",[0]*len(raw))
    check(len(raw)==len(ages),"Supply one time offset for each original reading")
    data["caps"] = [corrected(c,t) for c,t in zip(raw,ages)]
    q = Route(**data)
    offers = tuple(Offer(row["name"],rational(row["left"]),rational(row["right"]),
                         corrected(row["cap"],row.get("hours",0)),rational(row["cost"]))
                   for row in record["checks"])
    return Problem(q,rational(record["threshold"]),record["faults"],record["lost"],offers)


def describe(prob,answer):
    if isinstance(answer,Impossible):
        w = answer.peak
        sites = {o.name:o.far(w.location) for o in prob.offers}
        return {"result":"impossible","height":str(w.peak),"location":str(w.location),
                "original_positions":[str(x) for x in w.coordinates[1:]],
                "original_faults":sorted(w.bad),
                "follow_up_positions":{k:str(v) for k,v in sites.items()},
                "lost":[o.name for o in prob.offers if w.field(prob.route,sites[o.name])>o.cap]}
    points,_ = prob.geometry()
    return {"result":"optimal","cost":str(answer.cost),"checks":list(answer.chosen),
            "minimum_coverage":prob.lost+1,
            "lower_bound_weights":{str(x):str(w) for x,w in zip(points,answer.weights) if w}}


def verify(prob,record):
    check(type(record) is dict and record["result"] in ("optimal","impossible"),
          "Expected a plan or a witness")
    if record["result"]=="impossible":
        check(type(record["original_faults"]) is list and
              all(type(i) is int for i in record["original_faults"]),"Invalid fault indices")
        witness = Witness(rational(record["height"]),rational(record["location"]),
                          (Q(0),)+tuple(map(rational,record["original_positions"])),
                          frozenset(record["original_faults"]))
        answer = Impossible(witness)
    else:
        points,_ = prob.geometry()
        check(type(record["checks"]) is list and type(record["minimum_coverage"]) is int,
              "Invalid check list or coverage")
        w = record["lower_bound_weights"]
        check(type(w) is dict,"Expected point weights")
        answer = Plan(tuple(record["checks"]),rational(record["cost"]),
                      tuple(rational(w.get(str(x),0)) for x in points))
    answer.verify(prob)
    check(record==describe(prob,answer),"Noncanonical or inconsistent certificate")


def read(path):
    def unique(pairs):
        values=dict(pairs)
        check(len(values)==len(pairs),"Duplicate JSON key")
        return values
    return json.loads(path.read_text(encoding="utf-8-sig"),parse_float=Q,object_pairs_hook=unique)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("survey",type=Path)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--verify",type=Path)
    options.add_argument("--save",type=Path)
    args = parser.parse_args()
    try:
        p = load(read(args.survey))
        output = read(args.verify) if args.verify else describe(p,design(p))
        verify(p,output)
        text = json.dumps(output,indent=2)
        if args.save:
            with args.save.open("x",encoding="utf-8") as f:
                f.write(text+"\n")
        print(text)
    except (KeyError,TypeError,ValueError,OSError,ZeroDivisionError) as error:
        sys.exit(f"Check input or certificate. {error}")

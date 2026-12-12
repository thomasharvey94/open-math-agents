"""Latest possible launch for a fixed set of time-sensitive resurvey checks."""
import argparse
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import permutations
from math import factorial
from pathlib import Path
import json

from field_checks import load, read, design, Plan, Impossible
from planning import bands
from transect import rational, check


@dataclass(frozen=True)
class Schedule:
    order: tuple[int,...]
    finish: tuple[Q,...]    # hours since launch, indexed by original job number
    boundary: Q            # strict, in hours
    tight: Q               # compatible peak location at the boundary


class Walk:
    def __init__(self,record):
        self.problem = p = load(record)
        self.start = rational(record["origin_km"])
        self.speed = rational(record["speed_kmh"])
        self.T = rational(record["drift"])
        self.stage = tuple(rational(row["km"]) for row in record["checks"])
        self.service = tuple(rational(row["minutes"])/60 for row in record["checks"])
        self.jobs = tuple(range(len(p.offers)))
        check(0<=self.start<=p.route.length and self.speed>0 and self.T>0,
              "Use a position on the route, positive speed and positive drift")
        check(all(0<=z<=p.route.length for z in self.stage) and min(self.service,default=0)>=0,
              "Check service times and staging positions")
        check(all(rational(row.get("hours",0))==0 for row in record["checks"]),
              "Completion times replace follow-up hours. Remove prefilled offsets.")
        check(0<=p.lost<len(self.jobs),"The allowed losses must leave a check")
        self.bands = bands(p.route,p.height,p.faults)
        check(self.bands,"The original readings already exclude the threshold")

    def times(self,order):
        check(sorted(order)==list(self.jobs),"Visit each scheduled stop once")
        finish = [Q(0)]*len(self.jobs)
        elapsed,position = Q(0),self.start
        for j in order:
            elapsed += abs(position-self.stage[j])/self.speed + self.service[j]
            finish[j] = elapsed
            position = self.stage[j]
        return tuple(finish)

    def margin(self,finish):
        """Minimum of the (lost+1)-st largest job slack over all possible sites."""
        p = self.problem
        K = p.route.rate
        # Signal slack at x is the smaller of A-K*x and B+K*x.
        lines = []
        for i,o in enumerate(p.offers):
            m = p.height-o.cap-self.T*finish[i]
            lines.append((m+K*o.left,m-K*o.right))
        sites = {x for pair in self.bands for x in pair}
        for a,_ in lines:
            for _,b in lines:
                x = (a-b)/(2*K)
                if any(l<=x<=r for l,r in self.bands):
                    sites.add(x)
        def margin_at(x):
            v = K*x
            slacks = sorted((min(a-v,b+v) for a,b in lines),reverse=True)
            return slacks[p.lost]/self.T
        return min((margin_at(x),x) for x in sites)

    def evaluate(self,order):
        finish = self.times(order)
        return Schedule(tuple(order),finish,*self.margin(finish))

    def search(self):
        check(len(self.jobs)<=8,"Full ordering search supports at most eight checks")
        return min((self.evaluate(order) for order in permutations(self.jobs)),
                   key=lambda s:(-s.boundary,max(s.finish),s.order))

    def optimistic(self):
        """Lower travel time for each job separately, independent of order."""
        return tuple(abs(z-self.start)/self.speed+t for z,t in zip(self.stage,self.service))

    def completion_bound(self):
        lo,hi = min(self.stage),max(self.stage)
        distance = hi-lo + min(abs(self.start-lo),abs(self.start-hi))
        return distance/self.speed+sum(self.service)

    def after(self,finish,delay):
        delay=rational(delay)
        check(delay>=0,"Negative launch time")
        p=self.problem
        return replace(p,offers=tuple(replace(o,cap=o.cap+self.T*(delay+finish[i]))
                                     for i,o in enumerate(p.offers)))

    def verify(self,s):
        check(s==self.evaluate(s.order),"Inconsistent schedule")
        # Compare with the separate priced interval-cover solver at equality and below.
        late = design(self.after(s.finish,max(Q(0),s.boundary)))
        check(isinstance(late,Impossible),"Expected a counterexample at the deadline")
        if s.boundary>0:
            earlier = max(Q(0),s.boundary-Q(1,10**12))
            check(isinstance(design(self.after(s.finish,earlier)),Plan),
                  "Expected coverage immediately before the deadline")
        return late


def describe(w,s):
    p = w.problem
    late = w.verify(s)
    best_time = w.completion_bound()
    optimistic=w.optimistic()
    upper,site=w.margin(optimistic)
    check(upper>=s.boundary and best_time<=max(s.finish),"Invalid bounds")
    if upper>=0:
        check(isinstance(design(w.after(optimistic,upper)),Impossible),
              "Optimistic bound did not exclude all orders")
    raw = w.evaluate(w.jobs)
    return {
        "orders_checked":factorial(len(w.jobs)),
        "feasible_now":s.boundary>0,
        "start_strictly_before_minute":str(60*s.boundary) if s.boundary>0 else None,
        "duration_minutes":str(60*max(s.finish)),
        "fixed_checks_cost":str(sum(o.cost for o in p.offers)),
        "at_deadline_peak_km":str(late.peak.location),
        "upper_limit_from_direct_trips_minutes":str(60*upper),
        "direct_trips_bottleneck_km":str(site),
        "lower_limit_for_duration_minutes":str(60*best_time),
        "input_order_works_now":raw.boundary>0,
        "schedule":[{"name":p.offers[i].name,"complete_after_minutes":str(s.finish[i]*60)}
                    for i in s.order]
    }


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("walk",type=Path)
    parser.add_argument("--verify",type=Path)
    args = parser.parse_args()
    task = Walk(read(args.walk))
    result = describe(task,task.search())
    if args.verify:
        check(result==read(args.verify),"The stored schedule differs from the replay")
    print(json.dumps(result,indent=2))

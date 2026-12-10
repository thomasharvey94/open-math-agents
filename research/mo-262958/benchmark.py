"""100 depots and 10,000 destinations; independent exact optimum and optional full HiGHS."""
from argparse import ArgumentParser
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import sys
from time import perf_counter

import numpy as np


def local_module():
    spec = importlib.util.spec_from_file_location("transport",Path(__file__).with_name("transport.py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def instance():
    # A rural distribution district shares a line-haul tariff. Each delivery
    # has its own handling fee. Capacities are balanced using a known full dual.
    origin = np.arange(100)
    customer = np.arange(10000)
    region = customer//25
    ox,oy = 2*(origin%10),2*(origin//10)
    rx,ry = region%20,region//20
    route = (35*abs(ox[:,None]-rx)+39*abs(oy[:,None]-ry)
             + ((7*origin[:,None]+3*region)%17))
    cost = route+10+(13*customer%37)
    demand = 1+(7*customer+region)%5
    dual = 7*(origin%9)
    cheapest = (cost-dual[:,None]).argmin(axis=0)
    supply = np.zeros(len(origin),dtype=np.int64)
    np.add.at(supply,cheapest,demand)
    assert np.all(supply>0)
    optimum = sum(int(x)*int(y) for x,y in zip(supply,dual))
    optimum += sum(int(x)*int(y) for x,y in zip(demand,(cost-dual[:,None]).min(axis=0)))
    assert optimum == int(demand @ cost[cheapest,customer])
    groups = (ry//4)*5+rx//4
    return cost,supply,demand,groups,optimum


def run(full=True):
    tr = local_module()
    c,s,d,g,optimum = instance()
    start = perf_counter()
    result = tr.solve(c,s,d,g)
    grouped_seconds = perf_counter()-start
    assert result.lower == result.upper == optimum
    used = [Fraction(0) for _ in s]
    filled = [Fraction(0) for _ in d]
    independently_costed = 0
    entries = 0
    for i,j,amount in result.shipments(d):
        entries += 1
        used[i] += amount
        filled[j] += amount
        independently_costed += amount*int(c[i,j])
    assert used == list(s) and filled == list(d) and independently_costed == optimum
    report = {"full_arcs":int(c.size),"positive_shipments":entries,
              "iterations":[{"groups":v["groups"],"arcs":v["reduced_arcs"],
                 "lower":str(v["lower"]),"upper":str(v["upper"])} for v in result.history],
              "all_reduced_arcs":sum(v["reduced_arcs"] for v in result.history),
              "certified_optimum":int(optimum),"grouped_seconds":round(grouped_seconds,3)}
    if full:
        start = perf_counter()
        reference = tr._lp(c,s,d)
        report["full_highs_seconds"] = round(perf_counter()-start,3)
        if not reference.success:
            raise RuntimeError(reference.message)
        plan = np.rint(reference.x).astype(np.int64).reshape(c.shape)
        assert tr._feasible(plan,s,d) and int(np.sum(c*plan))==optimum
        report["full_highs_objective"] = int(np.sum(c*plan))
    return report


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--skip-full",action="store_true",
                     help="Skip the million-variable reference solve; always verify the exact optimum.")
    print(json.dumps(run(not arg.parse_args().skip_full),indent=2))

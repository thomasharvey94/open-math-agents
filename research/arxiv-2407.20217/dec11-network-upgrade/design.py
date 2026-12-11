"""Choose a six-terminal topology under one or more specified shared operating conditions."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import json


def read_profiles():
    return json.loads(Path(__file__).with_name("profiles.json").read_text())


def probability(profile,p,q):
    return sum(((1-q)*a+q*b)*p**k*(1-p)**(10-k)
               for k,(a,b) in enumerate(zip(profile["absent"],profile["present"])))


def compare(scenarios):
    if not scenarios or sum(weight for weight,_,_ in scenarios)!=1:
        raise ValueError("Regime weights must sum to one")
    if any(not 0<=x<=1 for row in scenarios for x in row):
        raise ValueError("All regime weights and link probabilities must be in [0,1]")
    profiles=read_profiles()
    rates=[sum(w*probability(r,p,q) for w,p,q in scenarios) for r in profiles]
    best=max(rates)
    return best,[(i+1,profiles[i]) for i,r in enumerate(rates) if r==best], rates


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regime", nargs=3, type=F, action="append", required=True,
                        metavar=("WEIGHT","ORDINARY_SURVIVAL","SPECIAL_SURVIVAL"))
    regimes=parser.parse_args().regime
    best,winners,_=compare(regimes)
    print("Best connectivity",best, f"({float(best):.12%})")
    for idx,r in winners:
        print("profile",idx,"ordinary endpoints with multiplicities",r["ordinary"],
              "special endpoints",r["special"])

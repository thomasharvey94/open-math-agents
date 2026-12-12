"""Compute exact design frontiers with known missing views and arbitrary faulty bins."""
import argparse
from itertools import combinations
from projection import design


def frontier(data,lost,errors):
    if lost<0 or errors<0:
        raise ValueError("Use nonnegative budgets")
    plans=data["plans"]
    feasible=[]
    for plan in plans:
        if len(plan["views"])<=lost:
            continue
        alternatives=[]
        for dropped in combinations(plan["views"],lost):
            keep=plan["id"]-sum(1<<i for i in dropped)
            alternatives.append((plans[keep]["distance"],dropped,plans[keep]["pair"]))
        gap,min_loss,pair=min(alternatives)
        if gap>2*errors:
            feasible.append((plan["bins"],len(plan["views"]),plan["views"],gap,min_loss,pair))
    return sorted(feasible)


def crosscheck(data,lost):
    # Independent check, remove the most informative views separately for each mask pair.
    matrix=data["readings"]
    diffs=[[sum(abs(x-y)>2 for x,y in zip(u,v)) for u,v in zip(a,b)]
           for a,b in combinations(matrix,2)]
    results={tuple(p["views"]):min(sum(sorted(row[i] for i in p["views"])[:len(p["views"])-lost])
                   for row in diffs) for p in data["plans"] if len(p["views"])>lost}
    for e in range(12):
        derived={tuple(v):g for _,_,v,g,_,_ in frontier(data,lost,e)}
        if derived!={v:g for v,g in results.items() if g>2*e}:
            raise ArithmeticError("Loss check failed")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lost",type=int,default=1)
    parser.add_argument("--errors",type=int,default=2)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    data=design()
    if args.check:
        for lost in range(7):
            crosscheck(data,lost)
        print("All 84 lost-view and fault-budget combinations passed.")
    options=frontier(data,args.lost,args.errors)
    if options:
        bins,_,views,margin,missing,pair=options[0]
        print("Least bin count",bins,"for views",views,"with minimum distance",margin)
        print("Worst example loses views",missing,"for masks",pair)
    else:
        print("No design in the six-view menu meets these requirements.")

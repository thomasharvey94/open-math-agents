"""Exact minimum-price dispatch frontier for the ten fictional offers."""
from fractions import Fraction as Q
from pathlib import Path
import json
from dispatch import Walk
from field_checks import read, design, Plan, verify, describe
from transect import check

here=Path(__file__).resolve().parent


def menu():
    record=read(here/"walk.json")
    offers=read(here/"river.json")["checks"]
    for o,km in zip(offers,[0,2,1,4,6,6,8,10,11,12],strict=True):
        o.update(km=km,minutes=6)
    return dict(record,checks=offers)


def run():
    data=menu()
    w=Walk(data)
    p=w.problem
    def subset(order):
        return Walk(dict(data,checks=[data["checks"][i] for i in order]))
    # Exact integer units. At 0.08 FU per hour and 1 FU per km, each km
    # equals 750 minutes of signal allowance. Use quarter minutes so all
    # band endpoints, line crossings and launch breakpoints are integral.
    def integer(x):
        check(int(x)==x,"Unsupported scenario scale")
        return int(x)
    check(w.T==Q(2,25) and p.route.rate==1 and p.lost==1,"Expected example rates")
    targets=[(integer(a*3000),integer(b*3000)) for a,b in w.bands]
    origins=[integer((o.right+o.cap-p.height)*3000) for o in p.offers]
    ends=[integer((o.left+p.height-o.cap)*3000) for o in p.offers]
    moves={z:[integer((abs(z-y)/w.speed+t)*240) for y,t in zip(w.stage,w.service)]
           for z in [w.start,*w.stage]}

    def covered(intervals):
        # Coverage by open intervals can drop at their right endpoints.
        for a,b in targets:
            for x in [a]+[end for _,end in intervals if a<end<=b]:
                if sum(l<x<r for l,r in intervals)<2:
                    return False
        return True

    def evaluate(order):
        part=subset(order)
        result=part.evaluate(part.jobs)
        # Replay only the winning orders with the independent solver below.
        return integer(result.boundary*240),sum(p.offers[i].cost for i in order)

    def next_plan(delay):
        # If the fixed route witnesses the direct-trip cost lower bound,
        # scanning other orders is unnecessary for this part of the frontier.
        optimistic=w.after(w.optimistic(),Q(delay,240))
        proof=design(optimistic)
        verify(optimistic,describe(optimistic,proof))
        if not isinstance(proof,Plan):
            return None,0
        direct=tuple(i for i,o in enumerate(p.offers) if o.name in proof.chosen)
        if delay==0:
            names=[o["name"] for o in read(here/"walk.json")["checks"]]
            order=tuple(next(i for i,o in enumerate(p.offers) if o.name==n) for n in names)
            proposal=(order[1],order[0],*order[2:])
        elif delay==36:
            first=next(i for i,o in enumerate(p.offers) if o.name=="Midpoint pier")
            proposal=(first,*sorted((i for i in direct if i!=first),key=lambda i:w.stage[i]))
        else:
            proposal=()
        if proposal:
            bound,price=evaluate(proposal)
            check(bound>delay and price==proof.cost,"First two certificates changed")
            return (price,bound,proposal),0
        # Exhaust the remaining affordable prefixes. Every future check
        # gets the earliest direct trip from the present position in the
        # pruning test. Any detour can only shrink its blocking interval.
        best=None
        visits=0
        def visit(order,rest,z,time,cost,fixed):
            nonlocal best,visits
            visits+=1
            if best and cost>best[0]:
                return
            if covered(fixed):
                stop,price=evaluate(order)
                check(stop>delay and price==cost,"Coverage and margin disagree")
                if not best or price<best[0] or (price==best[0] and stop>best[1]):
                    best=(price,stop,order)
                return
            possible=[]
            for j in sorted(rest):
                fee=cost+p.offers[j].cost
                if best and fee>best[0]:
                    continue
                finish=time+moves[z][j]
                span=(origins[j]+finish+delay,ends[j]-finish-delay)
                if span[0]<span[1]:
                    possible.append((j,finish,fee,span))
            if not covered(fixed+[span for _,_,_,span in possible]):
                return
            for j,finish,fee,span in possible:
                visit(order+(j,),rest-{j},w.stage[j],finish,fee,fixed+[span])
        check(all(o.cost>0 for o in p.offers),"Need positive prices to prune supersets")
        visit((),set(w.jobs),w.start,0,Q(0),[])
        return best,visits

    delay=0
    rows=[]
    while True:
        result,count=next_plan(delay)
        if result is None:
            rows.append({"from_minute":str(Q(delay,4)),"no_plan":True,"prefixes":count})
            return rows
        price,end,order=result
        part=subset(order)
        selected=part.evaluate(part.jobs)
        check(end>delay,"Non-increasing dispatch interval")
        part.verify(selected)
        rows.append({"from_minute":str(Q(delay,4)),"until_exclusive":str(Q(end,4)),
                     "cost":str(price),"order":[p.offers[i].name for i in order],"prefixes":count})
        delay=end


if __name__=="__main__":
    rows=run()
    reference=read(here/"fallback-plans.json")
    check(rows==reference,"Schedule frontier changed")
    print(json.dumps(rows,indent=2))

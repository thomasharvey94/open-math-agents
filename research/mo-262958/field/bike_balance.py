"""Replay a station-level transportation benchmark from Citi Bike's public archive.

Usage: python bike_balance.py path/to/JC-202404-citibike-tripdata.csv.zip
Dependencies: Python 3.10+ and NetworkX. All objective certificates use integers.
"""
import csv
import hashlib
import io
import sys
import zipfile
from collections import Counter, defaultdict
from datetime import date
from decimal import Decimal
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path
from statistics import median_low

import networkx as nx


ARCHIVE_SHA = "19449f31508b897e5fb62da55c2024ed41cac97096626b0cbad2ae313647d430"


def microdegrees(text):
    return round(Decimal(text)*10**6)


def read_month(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == ARCHIVE_SHA
    locations = defaultdict(lambda: [[],[]])
    days = defaultdict(Counter)
    trips = Counter()
    with zipfile.ZipFile(path) as archive:
        with archive.open("JC-202404-citibike-tripdata.csv") as stream:
            for row in csv.DictReader(io.TextIOWrapper(stream, encoding="utf8")):
                a, b = row["started_at"], row["ended_at"]
                left, right = row["start_station_id"], row["end_station_id"]
                if not all(x.startswith(("JC","HB")) for x in (left,right)):
                    continue
                if not all(row[p+s] for p in ("start_","end_") for s in ("lat","lng")):
                    continue
                for prefix, station in (("start_",left),("end_",right)):
                    locations[station][0].append(microdegrees(row[prefix+"lng"]))
                    locations[station][1].append(microdegrees(row[prefix+"lat"]))
                day = a[:10]
                if (day!=b[:10] or date.fromisoformat(day).weekday()>=5 or not
                        ("07:00:00"<=a[11:19]<=b[11:19]<"10:00:00")):
                    continue
                trips[day] += 1
                days[day][left] -= 1
                days[day][right] += 1
    # Fixed local map in tenths of a millimetre; tariffs round UP to metres.
    x0, y0 = -74000000, 40700000
    xy = {key: ((median_low(xs)-x0)*842,(median_low(ys)-y0)*1110)
          for key,(xs,ys) in locations.items()}
    # The integer unit is 0.1 mm (84,200 or 111,000 m per degree).
    assert len(days)==22
    return days,trips,xy


def distance(x,y):
    squared=(x[0]-y[0])**2+(x[1]-y[1])**2
    return (isqrt(squared-1)//10000+1) if squared else 0


def transport(supply,demand,cost):
    """Integral flow plus an independently checked residual dual certificate."""
    n,m=len(supply),len(demand)
    graph=nx.DiGraph()
    for i,a in enumerate(supply):
        graph.add_node(i,demand=-a)
    for j,b in enumerate(demand):
        graph.add_node(n+j,demand=b)
    for i in range(n):
        for j in range(m):
            graph.add_edge(i,n+j,weight=cost[i][j])
    objective, flow=nx.network_simplex(graph)
    x=[[flow[i][n+j] for j in range(m)] for i in range(n)]
    assert all(isinstance(v,int) and v>=0 for row in x for v in row)
    assert [sum(r) for r in x]==list(supply)
    assert [sum(r[j] for r in x) for j in range(m)]==list(demand)
    assert sum(x[i][j]*cost[i][j] for i in range(n) for j in range(m))==objective
    residual=[(i,n+j,cost[i][j]) for i in range(n) for j in range(m)]
    residual += [(n+j,i,-cost[i][j]) for i in range(n) for j in range(m) if x[i][j]]
    pot=[0]*(n+m)
    for _ in range(n+m):
        change=False
        for a,b,c in residual:
            if pot[b]>pot[a]+c:
                pot[b]=pot[a]+c
                change=True
        if not change:
            break
    assert all(pot[b]-pot[a]<=c for a,b,c in residual)
    alpha=[-p for p in pot[:n]]
    beta=pot[n:]
    assert sum(a*v for a,v in zip(supply,alpha))+sum(b*v for b,v in zip(demand,beta))==objective
    return objective, x, alpha


def grouped(supply,demand,cost,groups):
    masses=[sum(demand[j] for j in g) for g in groups]
    scale=lcm(*masses)
    reduced=[[sum(demand[j]*row[j] for j in g)*(scale//mass)
              for g,mass in zip(groups,masses)] for row in cost]
    value, flows, prices=transport(supply,masses,reduced)
    alpha=[F(a,scale) for a in prices]
    beta=[min(row[j]-a for row,a in zip(cost,alpha)) for j in range(len(demand))]
    lower=sum(a*x for a,x in zip(alpha,supply))+sum(b*x for b,x in zip(beta,demand))
    upper=0
    slack=[]
    for h,g in enumerate(groups):
        active=[i for i,row in enumerate(flows) if row[h]]
        local,_,_=transport([flows[i][h] for i in active], [demand[j] for j in g],
                            [[cost[i][j] for j in g] for i in active])
        upper+=local
        slack.append(local-sum(flows[i][h]*alpha[i] for i in active)
                     -sum(demand[j]*beta[j] for j in g))
    lift=F(value,scale)
    assert lower<=upper<=lift and min(slack)>=0 and sum(slack)==upper-lower
    return lower,upper,lift,slack


def adaptive(s,d,cost,coords,groups):
    """Split the geographic groups contributing the largest primal/dual gap."""
    lower,upper=F(0),None
    cumulative=iterations=0
    while True:
        bound,feasible,_,slack=grouped(s,d,cost,groups)
        lower=max(lower,bound)
        upper=feasible if upper is None else min(upper,feasible)
        iterations+=1
        cumulative+=len(s)*len(groups)
        if 100*upper<=101*lower:
            return lower,upper,len(groups)*len(s),cumulative,iterations
        # The group budget affects speed; each step still certifies the true LP.
        chosen=set()
        captured=F(0)
        for h in sorted(range(len(groups)),key=lambda h:(-slack[h],h)):
            if 3*captured>=2*sum(slack):
                break
            assert len(groups[h])>1 and slack[h]>0
            chosen.add(h)
            captured+=slack[h]
        assert chosen
        refined=[]
        for h,g in enumerate(groups):
            if h not in chosen:
                refined.append(g)
                continue
            spread=[max(coords[j][i] for j in g)-min(coords[j][i] for j in g) for i in (0,1)]
            axis=0 if spread[0]>=spread[1] else 1
            order=sorted(g,key=lambda j:(coords[j][axis],j))
            pivot=len(order)//2
            refined.extend((order[:pivot],order[pivot:]))
        groups=refined


def run(path):
    days,trips,xy=read_month(path)
    totals=Counter()
    for day,net in sorted(days.items()):
        send=sorted(i for i in net if net[i]>0)
        take=sorted(i for i in net if net[i]<0)
        s=[net[i] for i in send]
        d=[-net[i] for i in take]
        assert sum(s)==sum(d)>0
        cost=[[distance(xy[i],xy[j]) for j in take] for i in send]
        best,_,_=transport(s,d,cost)
        print(day, f"{trips[day]} trips, {sum(d)} bikes, {len(send)}x{len(take)}",
              f"full optimum {best} bike-metres")
        for side in (500,1000,2000):
            groups=defaultdict(list)
            for j,name in enumerate(take):
                x,y=xy[name]
                groups[x//(10000*side),y//(10000*side)].append(j)
            lower,upper,lift,_=grouped(s,d,cost,list(groups.values()))
            assert lower<=best<=upper<=lift
            # Exactly certify at most a one-percent penalty from the grouped plan.
            totals[side,"certified"] += 100*upper<=101*lower
            totals[side,"within"] += 100*upper<=101*best
            totals[side,"optimal"] += upper==best
            totals[side,"arcs"] += len(send)*len(groups)
            totals[side,"penalty"] += upper-best
            totals[side,"lift"] += lift-best
        lower,upper,last,total,rounds=adaptive(s,d,cost,[xy[x] for x in take],list(groups.values()))
        assert lower<=best<=upper and 100*upper<=101*best
        totals["adaptive arcs"]+=last
        totals["cumulative arcs"]+=total
        totals["adaptive premium"]+=upper-best
        totals["worst rounds"]=max(totals["worst rounds"],rounds)
        totals["arcs"]+=len(send)*len(take)
        totals["best"]+=best
        totals["bikes"]+=sum(d)
    print("All weekdays:",sum(trips.values()),"observed trips;",totals["bikes"],
          "redistributed bikes;",totals["best"],"optimal bike-metres;",totals["arcs"],"full arcs")
    for side in (500,1000,2000):
        print(side,"m cells:",*(f"{k}={totals[side,k]}" for k in
              ("arcs","certified","within","optimal","penalty")),
              "proportional-lift excess bike-metres >=",int(totals[side,"lift"]))
    print("Adaptive 1% certification for all 22 mornings:",
          *(f"{name}={totals[name]}" for name in
            ("adaptive arcs","cumulative arcs","adaptive premium","worst rounds")))


if __name__=="__main__":
    run(Path(sys.argv[1]))

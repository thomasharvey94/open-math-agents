"""Construct and audit closed capacitated truck plans for recorded bike imbalances."""
import argparse
import csv
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bike_balance import distance,read_month,transport


def route_cost(events,dist,depot):
    nodes = [depot]+[i for i,q in events]+[depot]
    return sum(dist[i][j] for i,j in zip(nodes,nodes[1:]))


def audit_route(events,net,dist,depot,capacity):
    load = 0
    tally = Counter()
    for i,q in events:
        assert i!=depot and isinstance(q,int) and q*net[i]>0
        tally[i]+=q
        load+=q
        assert 0<=load<=capacity
    assert load==0 and all(tally[i]==v for i,v in enumerate(net))
    return route_cost(events,dist,depot)


def greedy(net,dist,depot,capacity,exponent,fill,first=None):
    remaining = list(net)
    current,load = depot,0
    events = []
    while any(remaining):
        best = None
        for station,v in enumerate(remaining):
            if not v:
                continue
            q = min(v,capacity-load) if v>0 else -min(-v,load)
            if not q:
                continue
            # Changing fill policy generates competing feasible starts for 2-opt.
            multiplier = fill if (load<capacity/2)==(q<0) else 1.
            score = (dist[current][station]*multiplier/(abs(q)**exponent),station)
            if first is not None and not events and station==first:
                score = (-1,station)
            if best is None or score<best[0]:
                best = score,station,q
        assert best
        _,station,q = best
        events.append((station,q))
        remaining[station]-=q
        load+=q
        current=station
    return events


def consolidate(events):
    out = []
    for node,q in events:
        if out and out[-1][0]==node:
            out[-1] = (node,out[-1][1]+q)
        else:
            out.append((node,q))
    return out


def improve(events,dist,depot,capacity,stop_cost):
    # Reverse a block only if every intermediate cumulative load remains feasible.
    # Before reversal the block traverses levels P[i] ... P[j+1]. After reversal
    # its internal levels are reflections in P[i]+P[j+1].
    events = consolidate(events)
    while True:
        nodes = [depot]+[i for i,q in events]+[depot]
        pref = [0]
        for _,q in events:
            pref.append(pref[-1]+q)
        best = (0,None)
        for i in range(len(events)-1):
            low,high = min(pref[i:i+2]),max(pref[i:i+2])
            a,b = nodes[i:i+2]
            for j in range(i+1,len(events)):
                end = pref[j+1]
                low,high = min(low,end),max(high,end)
                reflection = pref[i]+end
                if reflection-high<0 or reflection-low>capacity:
                    continue
                c,d = nodes[j+1:j+3]
                gain = dist[a][b]+dist[c][d]-dist[a][c]-dist[b][d]
                if gain>best[0]:
                    best = (gain,('reverse',i,j))
        for i,(source,q) in enumerate(events):
            a,b = nodes[i],nodes[i+2]
            saving = dist[a][source]+dist[source][b]-dist[a][b]
            # Moving later subtracts q from the old levels on the traversed
            # interval. Moving earlier adds q. Track their extrema incrementally.
            for step in (-1,1):
                low,high = (pref[i],pref[i]) if step==-1 else (pref[i+1],pref[i+1])
                choices = range(i-1,-1,-1) if step==-1 else range(i+2,len(events)+1)
                for k in choices:
                    low,high = min(low,pref[k]),max(high,pref[k])
                    if low-step*q<0 or high-step*q>capacity:
                        break
                    c,d = nodes[k],nodes[k+1]
                    gain = saving+dist[c][d]-dist[c][source]-dist[source][d]
                    if source in (c,d):
                        gain+=stop_cost
                    if gain>best[0]:
                        best = (gain,('move',i,k))
        if not best[0]:
            return events
        op,i,j = best[1]
        if op=='reverse':
            events = consolidate(events[:i]+events[i:j+1][::-1]+events[j+1:])
        else:
            event = events.pop(i)
            events.insert(j-(j>i),event)
            events = consolidate(events)


def initial_candidates(net,dist,depot,cap):
    legs = [greedy(net,dist,depot,cap,e,f) for e in (0,.35,.7) for f in (.6,1,2)]
    # A feasible route for the reverse balance, traversed backwards, repairs the
    # forward balance. This gives a second family without altering the instance.
    reversed_net = [-v for v in net]
    for e in (0,.5):
        for f in (1,2):
            reverse = greedy(reversed_net,dist,depot,cap,e,f)
            legs.append([(i,-q) for i,q in reversed(reverse)])
    return legs


def solve_route(net,dist,depot,cap):
    candidates = sorted(initial_candidates(net,dist,depot,cap),key=lambda v:route_cost(v,dist,depot))
    winners = []
    seen = set()
    for route in candidates:
        key = tuple(route)
        if key in seen:
            continue
        seen.add(key)
        for stop_cost in (0,500):
            checked = improve(route,dist,depot,cap,stop_cost)
            winners.append((audit_route(checked,net,dist,depot,cap),checked))
        if len(seen)==4:
            break
    shortest = min(winners,key=lambda v:(v[0],len(v[1])))
    fastest = min(winners,key=lambda v:v[0]+500*len(v[1]))
    return shortest,fastest


def instances(path,street=None):
    days,trips,xy = read_month(path)
    # Illustrative depot at (-74.050, 40.735) degrees, converted by the same
    # fixed local projection that supplies the per-metre distance tariff.
    depot_xy = (-50000*842,35000*1110)
    for day,netmap in sorted(days.items()):
        keys = sorted(k for k,v in netmap.items() if v)
        coords = [xy[k] for k in keys]+[depot_xy]
        net = [netmap[k] for k in keys]+[0]
        depot = len(keys)
        named = keys+['DEPOT']
        dist = ([[street[i][j] for j in named] for i in named] if street is not None
                else [[distance(a,b) for b in coords] for a in coords])
        supply = [i for i,v in enumerate(net) if v>0]
        demand = [i for i,v in enumerate(net) if v<0]
        work,_,_ = transport([net[i] for i in supply],[-net[i] for i in demand],
                             [[dist[i][j] for j in demand] for i in supply])
        yield day,named,coords,net,depot,dist,work


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--with-cuts',action='store_true')
    p.add_argument('--street-matrix',type=Path)
    args = p.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    results = []
    street = None
    if args.street_matrix:
        from street_metric import load_metric
        street = load_metric(args.street_matrix)
    for day,keys,coords,net,depot,dist,work in instances(args.archive,street):
        routes = {}
        for cap in (10,20,30):
            (value,events),(fast,fast_events) = solve_route(net,dist,depot,cap)
            bound = (work+cap-1)//cap
            if args.with_cuts:
                from route_lower import lower_bounds
                cut,certificate = lower_bounds(coords,net,depot,cap,dist)
                bound = max(bound,cut)
            else:
                certificate = None
            assert bound<=value
            routes[cap] = dict(upper_m=value,lower_m=bound,stops=[[keys[i],q] for i,q in events],
                               time_plan_m=fast,time_plan=[[keys[i],q] for i,q in fast_events],
                               cut_certificate=certificate)
            results.append(dict(day=day,capacity=cap,bikes=sum(max(v,0) for v in net),
                                stations=depot,stops=len(events),bike_metres=work,
                                lower_truck_m=bound,upper_truck_m=value,fast_truck_m=fast,
                                fast_stops=len(fast_events),
                                unavoidable_stops=sum((abs(q)+cap-1)//cap for q in net)))
        out = dict(day=day,stations=keys,routes=routes)
        (args.output/(day+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='utf8')
    with (args.output/'summary.csv').open('w',newline='',encoding='utf8') as f:
        w = csv.DictWriter(f,fieldnames=list(results[0]))
        w.writeheader()
        w.writerows(results)
    for cap in (10,20,30):
        batch = [r for r in results if r['capacity']==cap]
        print(cap,[(k,sum(r[k] for r in batch)) for k in ('bikes','stops','lower_truck_m','upper_truck_m')])

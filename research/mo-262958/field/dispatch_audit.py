"""Package and independently replay integer routes and truck-shift lower bounds."""
import argparse
from collections import Counter
from contextlib import nullcontext
import csv
from fractions import Fraction
import json
from pathlib import Path
import sys
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import instances
from route_dual import dual_lower_bounds,verify_dual
from route_lower import verify_certificate

SHIFT_UNITS = 25*8*3600


def check_tour(tour,keys,net,dist,depot,cap):
    # Independent route audit. Positive service takes bikes on board.
    key_to_index = {key:i for i,key in enumerate(keys)}
    load,travel,current = 0,0,depot
    handled = [0]*len(net)
    for name,q in tour:
        i = key_to_index[name]
        if type(q) is not int or not q or i==depot or q*net[i]<=0:
            raise ValueError("unexpected service event")
        travel += dist[current][i]
        current = i
        handled[i] += q
        load += q
        if not 0<=load<=cap:
            raise ValueError("truck capacity violated")
    travel += dist[current][depot]
    if load or handled!=net:
        raise ValueError("inventory not restored")
    return travel


def departure_cost(dist,depot):
    return [[c+(500 if i!=depot and i!=j else 0) for j,c in enumerate(row)]
            for i,row in enumerate(dist)]


def read_improvements(paths):
    records = {}
    for p in paths:
        for row in json.loads(p.read_text(encoding='utf8'))['plans']:
            records.setdefault((row['day'],row['capacity']),[]).append(row['route'])
    return records


def candidate_tours(day,cap,raw,improvements):
    for q in (10,20,30):
        if q<=cap:
            yield raw[str(q)]['stops']
            yield raw[str(q)]['time_plan']
            yield from improvements.get((day,q),[])


def create_day(info,source,improvements):
    day,keys,_,net,depot,dist,work = info
    raw = json.loads((source/(day+'.json')).read_text(encoding='utf8'))
    assert raw['stations']==keys
    ctime = departure_cost(dist,depot)
    schedules = {}
    for cap in (10,20,30):
        best = [(check_tour(p,keys,net,dist,depot,cap),len(p),p)
                for p in candidate_tours(day,cap,raw['routes'],improvements)]
        distance = min(best,key=lambda r:r[:2])
        fastest = min(best,key=lambda r:r[0]+500*r[1])
        cut = raw['routes'][str(cap)]['cut_certificate']
        _,cd = dual_lower_bounds(net,depot,cap,dist,cut)
        _,ct = dual_lower_bounds(net,depot,cap,ctime,cut)
        schedules[str(cap)] = dict(distance=distance[2],fastest=fastest[2],cut=cut,
                                   distance_dual=cd,time_dual=ct)
    return dict(stations=keys,plans=schedules)


def replay_day(info,record):
    day,keys,_,net,depot,dist,work = info
    if record['stations']!=keys:
        raise ValueError("stations out of order")
    rows = []
    ctime = departure_cost(dist,depot)
    bikes = sum(max(q,0) for q in net)
    for cap in (10,20,30):
        plan = record['plans'][str(cap)]
        lower = max((work+cap-1)//cap,
                    verify_certificate(net,depot,cap,dist,plan['cut']),
                    verify_dual(net,depot,cap,dist,plan['distance_dual']))
        upper = check_tour(plan['distance'],keys,net,dist,depot,cap)
        travel = check_tour(plan['fastest'],keys,net,dist,depot,cap)
        stops = len(plan['fastest'])
        mandatory = sum((abs(q)+cap-1)//cap for q in net)
        fixed = 25*60*bikes
        time_cost = max(verify_dual(net,depot,cap,ctime,plan['time_dual']),lower+500*mandatory)
        if 'state_dual' in plan:
            from load_states import verify
            time_cost = max(time_cost,verify(net,depot,cap,dist,plan['state_dual']))
        early = fixed+6*time_cost
        late = fixed+6*(travel+500*stops)
        assert lower<=upper<=travel and early<=late
        decision = 'feasible' if late<=SHIFT_UNITS else 'infeasible' if early>SHIFT_UNITS else 'unresolved'
        # A uniform tariff multiplier below this rational threshold preserves
        # this feasible tour within the shift at the specified service times.
        multiplier = Fraction(SHIFT_UNITS-fixed-3000*stops,6*travel)
        rows.append(dict(day=day,capacity=cap,bikes=bikes,unavoidable_stops=mandatory,
                         lower_truck_m=lower,upper_truck_m=upper,time_route_m=travel,time_route_stops=stops,
                         lower_time_units=early,upper_time_units=late,seconds_per_unit='1/25',
                         shift=decision,route_multiplier_limit=str(multiplier)))
    return rows


def run(args):
    street = None
    if args.street_matrix:
        from street_metric import load_metric
        street = load_metric(args.street_matrix)
    rows = []
    improvements = read_improvements(args.improvements)
    states=[json.loads(p.read_text(encoding='utf8')) for p in args.state]
    creating=args.create_from or args.refine_from
    if args.refine_from and args.refine_from.resolve()==args.witness.resolve():
        raise ValueError("use a distinct destination for the refined archive")
    previous=ZipFile(args.refine_from) if args.refine_from else nullcontext()
    with previous as old, ZipFile(args.witness,'w' if creating else 'r') as z:
        for info in instances(args.archive,street):
            name = info[0]+'.json'
            if args.create_from:
                record = create_day(info,args.create_from,improvements)
            elif args.refine_from:
                day,keys,_,net,depot,dist,_=info
                record=json.loads(old.read(name))
                for key,plan in record['plans'].items():
                    cap=int(key)
                    candidates=[plan['distance'],plan['fastest']]
                    for small in (10,20,30):
                        if small<=cap:
                            candidates+=improvements.get((day,small),[])
                    scored=[(check_tour(p,keys,net,dist,depot,cap),len(p),p) for p in candidates]
                    plan['distance']=min(scored,key=lambda r:r[:2])[2]
                    plan['fastest']=min(scored,key=lambda r:r[0]+500*r[1])[2]
                    optional=[s[day+':'+key] for s in states if day+':'+key in s]
                    if 'state_dual' in plan:
                        optional.append(plan['state_dual'])
                    if optional:
                        from load_states import verify
                        plan['state_dual']=max(optional,key=lambda c:verify(net,depot,cap,dist,c))
            else:
                record = json.loads(z.read(name))
            if creating:
                zi = ZipInfo(name,(2026,12,10,0,0,0))
                zi.compress_type = ZIP_DEFLATED
                z.writestr(zi,json.dumps(record,separators=(',',':')))
            rows.extend(replay_day(info,record))
        assert len(z.namelist())==22 and len(rows)==66 and len(set(z.namelist()))==22
    if args.summary:
        with args.summary.open('w',encoding='utf8',newline='') as f:
            writer = csv.DictWriter(f,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    for cap in (10,20,30):
        batch = [r for r in rows if r['capacity']==cap]
        print(cap,dict(Counter(r['shift'] for r in batch)), 'distance lower/upper',
              sum(r['lower_truck_m'] for r in batch),sum(r['upper_truck_m'] for r in batch))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('witness',type=Path)
    p.add_argument('--street-matrix',type=Path)
    source=p.add_mutually_exclusive_group()
    source.add_argument('--create-from',type=Path)
    source.add_argument('--refine-from',type=Path)
    p.add_argument('--state',nargs='*',type=Path,default=[])
    p.add_argument('--improvements',type=Path,nargs='*',default=[])
    p.add_argument('--summary',type=Path)
    run(p.parse_args())

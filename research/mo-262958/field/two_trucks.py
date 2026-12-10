"""Split complete bike requests across simultaneous closed truck routes."""
import argparse
from collections import deque
import csv
import json
from pathlib import Path
from random import Random
import sys
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import improve,instances
from dispatch_audit import SHIFT_UNITS,check_tour,replay_day
from shift_search import search
from street_metric import load_metric


def requests(route,lifo):
    onboard=deque()
    batches=[]
    for t,(_,q) in enumerate(route):
        if q>0:
            onboard.append([t,q])
            continue
        left=-q
        while left:
            entry=onboard[-1] if lifo else onboard[0]
            sent=min(left,entry[1])
            batches.append((entry[0],t,sent))
            entry[1]-=sent
            left-=sent
            if not entry[1]:
                if lifo:
                    onboard.pop()
                else:
                    onboard.popleft()
    assert not onboard
    return batches


def to_route(events,batches):
    amounts={}
    for p,d,n in batches:
        amounts[p]=amounts.get(p,0)+n
        amounts[d]=amounts.get(d,0)-n
    return [(events[i][0],q) for i,q in sorted(amounts.items()) if q]


def duration(events,dist,depot):
    nodes=[depot]+[i for i,_ in events]+[depot]
    travel=sum(dist[i][j] for i,j in zip(nodes,nodes[1:]))
    return 6*travel+3000*len(events)+1500*sum(max(q,0) for _,q in events)


def split(events,xy,dist,depot,cap):
    best=None
    shortlist=[]
    for lifo in (False,True):
        lots=requests(events,lifo)
        for mode in range(7):
            def key(request):
                p,d,_=request
                if mode<3:
                    return (p+d,p,d)[mode]
                a,b=xy[events[p][0]],xy[events[d][0]]
                dx,dy=[(1,0),(0,1),(1,1),(1,-1)][mode-3]
                return dx*(a[0]+b[0])+dy*(a[1]+b[1])
            ordered=sorted(lots,key=key)
            # Each prefix adds whole matched requests to one vehicle and removes
            # them from the other. Under metric costs the first tour duration is
            # nondecreasing and the second is nonincreasing as the prefix grows.
            lo,hi=0,len(ordered)
            def candidate(k):
                routes=[to_route(events,ordered[:k]),to_route(events,ordered[k:])]
                times=[duration(r,dist,depot) for r in routes]
                return max(times),times,routes
            while hi-lo>1:
                mid=(lo+hi)//2
                _,times,_=candidate(mid)
                if times[0]<times[1]:
                    lo=mid
                else:
                    hi=mid
            for k in range(max(1,lo-2),min(len(ordered),hi+3)):
                score,_,routes=candidate(k)
                if best is None or score<best[0]:
                    best=score,routes
                shortlist.append((score,routes))
    for _,routes in sorted(shortlist,key=lambda r:r[0])[:3]:
        solution=[improve(r,dist,depot,cap,500) for r in routes]
        score=max(duration(r,dist,depot) for r in solution)
        if score<best[0]:
            best=score,solution
    return best


def check_pair(named,info,cap):
    _,keys,_,net,depot,dist,_=info
    if len(named)!=2:
        raise ValueError("expected exactly two routes")
    total=[0]*len(keys)
    times=[]
    for r in named:
        sub=[0]*len(keys)
        for name,q in r:
            i=keys.index(name)
            assert q*net[i]>0
            sub[i]+=q
        assert sum(sub)==0
        travel=check_tour(r,keys,sub,dist,depot,cap)
        times.append(6*travel+3000*len(r)+1500*sum(max(q,0) for q in sub))
        total=[a+b for a,b in zip(total,sub)]
    assert total==net
    return max(times)


def polish_pair(routes,info,cap):
    """Shift individual matched pickups and deliveries, then optimize each tour."""
    day,keys,_,net,depot,dist,_=info
    rng=Random(262958+int(day[-2:]))
    def polish(route,budget):
        sub=[0]*len(keys)
        for i,q in route:
            sub[i]+=q
        return list(search(sub,dist,depot,cap,route,rng,budget,6,80))
    def insert(route,station,q,position):
        trial=route[:position]+[(station,q)]+route[position:]
        from capacity_routes import consolidate
        return consolidate(trial)
    def add_pair(route,p,d,q):
        # Insert the matched quantity as a pickup followed by a delivery.
        # The old load between these events must have q available positions.
        loads=[0]
        for _,v in route:
            loads.append(loads[-1]+v)
        cost0=duration(route,dist,depot)
        nodes=[depot]+[i for i,_ in route]+[depot]
        best=None
        for a in range(len(nodes)-1):
            mx=loads[a]
            for b in range(a,len(nodes)-1):
                mx=max(mx,loads[b])
                if mx+q>cap:
                    break
                if a==b:
                    gain=dist[nodes[a]][p]+dist[p][d]+dist[d][nodes[a+1]]-dist[nodes[a]][nodes[a+1]]
                    stops=2-int(nodes[a]==p)-int(nodes[a+1]==d)
                else:
                    gain=(dist[nodes[a]][p]+dist[p][nodes[a+1]]-dist[nodes[a]][nodes[a+1]]
                          +dist[nodes[b]][d]+dist[d][nodes[b+1]]-dist[nodes[b]][nodes[b+1]])
                    stops=2-int(p in (nodes[a],nodes[a+1]))-int(d in (nodes[b],nodes[b+1]))
                score=cost0+6*gain+3000*stops+1500*q
                if best is None or score<best[0]:
                    best=(score,a,b)
        if best is None:
            return None
        _,a,b=best
        # Insert backwards to keep the old indices.
        arr=route[:b]+[(d,-q)]+route[b:]
        return insert(arr,p,q,a)
    options=[polish(r,100) for r in routes]
    best_score=max(duration(r,dist,depot) for r in options)
    if best_score<max(duration(r,dist,depot) for r in routes):
        routes=options
    else:
        best_score=max(duration(r,dist,depot) for r in routes)
    for _ in range(10):
        if best_score<=SHIFT_UNITS:
            break
        a=int(duration(routes[1],dist,depot)>duration(routes[0],dist,depot))
        send,recv=routes[a],routes[1-a]
        trials=[]
        seen=set()
        for lifo in (False,True):
            for p,d,qmax in requests(send,lifo):
                for q in {1,qmax}:
                    if (p,d,q) in seen:
                        continue
                    seen.add((p,d,q))
                    adjusted=[(v,w+(-q if i==p else q if i==d else 0)) for i,(v,w) in enumerate(send)]
                    modified=[z for z in adjusted if z[1]]
                    added=add_pair(recv,send[p][0],send[d][0],q)
                    if added:
                        trials.append((max(duration(modified,dist,depot),duration(added,dist,depot)),
                                       modified,added))
        improved=False
        for _,modified,added in sorted(trials,key=lambda v:v[0])[:5]:
            # The removed bikes were paired onboard, so their deletion cannot
            # create a negative load. Verify both routes against the archive.
            changed=[improve(r,dist,depot,cap,500) for r in (modified,added)]
            score=max(duration(r,dist,depot) for r in changed)
            if score<best_score:
                routes=changed
                best_score=score
                improved=True
        if not improved:
            break
    named=[[(keys[i],q) for i,q in route] for route in routes]
    assert check_pair(named,info,cap)==best_score
    return routes


def main(args):
    street=load_metric(args.street)
    if args.capacity_floor:
        floor=json.loads(args.capacity_floor.read_text(encoding='utf8'))
        floor_verified=False
    extra={}
    for day,cap,path in args.improve_pair:
        extra[(day,int(cap))]=json.loads(Path(path).read_text(encoding='utf8'))
    results=[]
    with ZipFile(args.singles) as singles,ZipFile(args.witness,'w' if args.create else 'r') as z:
        for info in instances(args.trips,street):
            day,keys,xy,_,depot,dist,_=info
            name=day+'.json'
            original=json.loads(singles.read(name))
            checks=replay_day(info,original)
            if args.capacity_floor and day==floor['day']:
                from fleet_capacity import lower_replay
                _,_,_,_,depot,dist,_=info
                # Shortcut the intermediate empty-depot visit in any pair of
                # tours. The concatenated route never needs more capacity.
                assert all(dist[i][j]<=dist[i][depot]+dist[depot][j]
                           for i in range(len(dist)) for j in range(len(dist)))
                floor_verified=(floor['capacity']==floor['certificate']['capacity']
                                and lower_replay(info,floor['certificate'])==floor['time_units']
                                and floor['time_units']>2*SHIFT_UNITS)
                if not floor_verified:
                    raise ValueError("two-truck capacity floor not proved")
            if args.create:
                pairs={}
                for cap in (10,20,30):
                    plan=original['plans'][str(cap)]
                    choices=[[(keys.index(a),q) for a,q in plan[k]] for k in ('distance','fastest')]
                    choice=min((split(r,xy,dist,depot,cap) for r in choices),key=lambda s:s[0])
                    routes=choice[1] if choice[0]<=SHIFT_UNITS else polish_pair(choice[1],info,cap)
                    pairs[str(cap)]=[[[keys[i],q] for i,q in route] for route in routes]
                    alternative=extra.get((day,cap))
                    if alternative and check_pair(alternative,info,cap)<check_pair(pairs[str(cap)],info,cap):
                        pairs[str(cap)]=alternative
                f=ZipInfo(name,(2026,12,10,0,0,0))
                f.compress_type=ZIP_DEFLATED
                z.writestr(f,json.dumps(pairs,separators=(',',':')))
            else:
                pairs=json.loads(z.read(name))
            for row in checks:
                cap=row['capacity']
                upper=check_pair(pairs[str(cap)],info,cap)
                results.append(dict(day=day,capacity=cap,one_truck=row['shift'],pair_units=upper,
                                    two_fit=upper<=SHIFT_UNITS,minimum_two=
                                    row['shift']=='infeasible' and upper<=SHIFT_UNITS))
    if args.summary:
        with args.summary.open('w',newline='',encoding='utf8') as f:
            w=csv.DictWriter(f,fieldnames=list(results[0]))
            w.writeheader()
            w.writerows(results)
    for q in (10,20,30):
        g=[r for r in results if r['capacity']==q]
        print(q,'two shifts fit',sum(r['two_fit'] for r in g),'of',len(g),'minimum two',sum(r['minimum_two'] for r in g),
              'worst makespan',max(r['pair_units'] for r in g)/90000)
    if args.capacity_floor:
        target=floor['capacity']+1
        relevant=[r for r in results if r['capacity']==target]
        assert floor_verified and len(relevant)==22 and all(r['two_fit'] for r in relevant)
        print(f"Exact smallest equal capacity across all 22 dates for two eight-hour trucks: {target} bikes.")


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('trips',type=Path)
    p.add_argument('street',type=Path)
    p.add_argument('singles',type=Path)
    p.add_argument('witness',type=Path)
    p.add_argument('--create',action='store_true')
    p.add_argument('--summary',type=Path)
    p.add_argument('--capacity-floor',type=Path)
    p.add_argument('--improve-pair',nargs=3,action='append',default=[],metavar=('DAY','CAPACITY','JSON'))
    main(p.parse_args())

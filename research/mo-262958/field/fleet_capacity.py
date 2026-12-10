"""Certify capacity brackets under the eight-hour, single-truck street model."""
import argparse
import hashlib
from itertools import accumulate
import json
from fractions import Fraction
from math import ceil
from pathlib import Path
from random import Random
import sys
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import audit_route,instances,solve_route
from dispatch_audit import SHIFT_UNITS,check_tour,departure_cost
from route_dual import dual_lower_bounds,verify_dual
from route_lower import lower_bounds,verify_certificate,_candidate_masks
from shift_search import route_score,search
from street_metric import load_metric


def bike_count(net):
    return sum(max(q,0) for q in net)


def lower(info,cap,rich=False):
    _,_,xy,net,depot,dist,work = info
    _,cut = lower_bounds(xy,net,depot,cap,dist)
    seed=cut
    if rich:
        # Candidate sets seed the LP only. The stored answer is rechecked against
        # every directed vehicle arc using integer arithmetic.
        masks=_candidate_masks(xy,depot,dist)
        groups={tuple(i for i in range(len(net)) if mask>>i&1) for mask in masks}
        for i in range(len(net)):
            if i==depot:
                continue
            near=sorted((j for j in range(len(net)) if j!=depot),key=lambda j:(dist[i][j],j))
            for m in range(2,min(16,len(near))+1):
                for sign in (-1,1):
                    subset=tuple(sorted(j for j in near[:m] if sign*net[j]>0))
                    if subset:
                        groups.add(subset)
        seed={"scale":1_000_000,"cuts":[{"stations":list(s),"weight_units":1} for s in sorted(groups)]}
    _,dual = dual_lower_bounds(net,depot,cap,departure_cost(dist,depot),seed)
    cert = {"capacity":cap,"cut":cut,"dual":dual}
    return cert,lower_replay(info,cert)


def lower_replay(info,cert):
    _,_,_,net,depot,dist,work = info
    q = cert["capacity"]
    assert 1<=q<=bike_count(net)
    stops = sum((abs(v)+q-1)//q for v in net)
    travel = max(verify_certificate(net,depot,q,dist,cert["cut"]),(work+q-1)//q)
    if "distance_dual" in cert:
        travel=max(travel,verify_dual(net,depot,q,dist,cert["distance_dual"]))
    combined = verify_dual(net,depot,q,departure_cost(dist,depot),cert["dual"])
    return 1500*bike_count(net)+6*max(travel+500*stops,combined)


def load_arcs(net,depot,dist,cap,bucket):
    """Service on arrival. At both extremes of each attainable quantity interval
    the dual inequality suffices for every integer transfer in the same bin pair."""
    size=cap//bucket+1
    bins=[]
    for i in range(len(net)):
        valid=[]
        for h in range(size):
            a=max(h*bucket,int(net[i]>0))
            b=min((h+1)*bucket-1,cap-int(net[i]<0),0 if i==depot else cap)
            if a<=b:
                valid.append((h,a,b))
        bins.append(valid)
    for i in range(len(net)):
        for h,a,b in bins[i]:
            for j in range(len(net)):
                if i==j:
                    continue
                if j==depot:
                    if a==0:
                        yield i,j,h,0,0,dist[i][j]
                else:
                    for l,c,d in bins[j]:
                        lo=max(c-b,1 if net[j]>0 else net[j])
                        hi=min(d-a,net[j] if net[j]>0 else -1)
                        if lo<=hi:
                            yield i,j,h,l,lo,dist[i][j]+500
                            if lo<hi:
                                yield i,j,h,l,hi,dist[i][j]+500


def state_score(info,cert):
    _,_,_,net,depot,dist,_=info
    cap=cert["capacity"]
    bucket=cert.get("bucket",1)
    assert 1<=bucket<=cap+1
    size=cap//bucket+1
    V,W,z=cert["potential"],cert["service_price"],cert["visit_price"]
    scale=cert["scale"]
    assert 1<=cap<=bike_count(net) and scale>0 and all(type(x) is int for x in V+W+z)
    assert len(V)==len(net)*size and len(W)==len(z)==len(net) and min(z)>=0
    visits=[(abs(x)+cap-1)//cap for x in net]
    visits[depot]=1
    score=sum(w*n+p*m for w,n,p,m in zip(W,net,z,visits))
    escapes=[[0]*len(net) for _ in net]
    for subset,y in cert["cut_prices"]:
        s=set(subset)
        assert s and len(s)==len(subset) and depot not in s and 0<=min(s) and max(s)<len(net)
        assert type(y) is int and y>0
        score+=y*max(1,(abs(sum(net[i] for i in s))+cap-1)//cap)
        for i in s:
            for j in range(len(net)):
                if j not in s:
                    escapes[i][j]+=y
    # Independently enumerate actual integer loads and served lots. The solver
    # can use coarser bins, but verification tests every individual transition.
    numerator=denominator=1
    for i in range(len(net)):
        for h in range(cap+1):
            if i==depot and h or net[i]>0 and h==0 or net[i]<0 and h==cap:
                continue
            for j in range(len(net)):
                if i==j:
                    continue
                if j==depot:
                    lo,hi=0,0 if h==0 else -1
                elif net[j]>0:
                    lo,hi=1,min(net[j],cap-h)
                else:
                    lo,hi=max(net[j],-h),-1
                amount=scale*(dist[i][j]+500*(j!=depot))
                common=V[i*size+h//bucket]+z[j]+escapes[i][j]
                for q in range(lo,hi+1):
                    lhs=common-V[j*size+(h+q)//bucket]+q*W[j]
                    if lhs*numerator>amount*denominator:
                        numerator,denominator=amount,lhs
    certified=ceil(Fraction(score*numerator,scale*denominator))
    return 1500*bike_count(net)+6*certified


def state_bound(info,cap,bucket):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    _,_,_,net,depot,dist,_=info
    n=len(net)
    base,_=lower(info,cap,True)
    subsets=[set(c["stations"]) for c in base["dual"]["cuts"]]
    keys=[sorted(s) for s in subsets]
    size=cap//bucket+1
    arc=np.asarray(list(load_arcs(net,depot,dist,cap,bucket)),dtype=int)
    i,j,h,l,q,cost=arc.T
    rows=np.arange(len(cost))
    m=n*size
    ar=[rows]*4
    ac=[i*size+h,j*size+l,m+j,m+n+j]
    av=[np.ones(len(rows)),-np.ones(len(rows)),q,np.ones(len(rows))]
    for u,s in enumerate(subsets):
        flags=np.array([a in s for a in range(n)])
        r=rows[flags[i]&~flags[j]]
        ar.append(r); ac.append(np.full(len(r),m+2*n+u)); av.append(np.ones(len(r)))
    A=coo_matrix((np.concatenate(av),(np.concatenate(ar),np.concatenate(ac))),
                 shape=(len(rows),m+2*n+len(subsets))).tocsr()
    visits=[(abs(x)+cap-1)//cap for x in net]; visits[depot]=1
    demands=[max(1,(abs(sum(net[x] for x in s))+cap-1)//cap) for s in subsets]
    obj=np.array([0]*m+net+visits+demands,dtype=float)
    bounds=[(None,None)]*(m+n)+[(0,None)]*(n+len(subsets))
    bounds[depot*size]=(0,0)
    res=linprog(-obj,A_ub=A,b_ub=cost,bounds=bounds,method="highs-ds")
    if not res.success:
        raise ValueError(res.message)
    scale=1_000_000
    v=[round(x*scale) for x in res.x]
    cert={"capacity":cap,"bucket":bucket,"scale":scale,"potential":v[:m],"service_price":v[m:m+n],
          "visit_price":v[m+n:m+2*n],"cut_prices":[[s,y] for s,y in zip(keys,v[m+2*n:]) if y]}
    return cert,state_score(info,cert)


def tour(info,cap,attempts=12,kicks=0,width=0,seed=352):
    day,keys,_,net,depot,dist,_ = info
    _,(_,baseline) = solve_route(net,dist,depot,cap)
    route = baseline
    if 1500*bike_count(net)+6*route_score(route,dist,depot)>SHIFT_UNITS and attempts:
        route = search(net,dist,depot,cap,baseline,Random(seed+int(day[-2:])),attempts,width,kicks)
    distance = audit_route(route,net,dist,depot,cap)
    actual = max(accumulate(q for _,q in route))
    witness = {"capacity":actual,"tour":[[keys[i],q] for i,q in route]}
    units = 1500*bike_count(net)+6*(distance+500*len(route))
    assert units==tour_replay(info,witness)
    return witness,units


def tour_replay(info,cert):
    _,keys,_,net,depot,dist,_ = info
    q = cert["capacity"]
    assert q==max(accumulate(v for _,v in cert["tour"]))
    distance = check_tour(cert["tour"],keys,net,dist,depot,q)
    return 1500*bike_count(net)+6*(distance+500*len(cert["tour"]))


def record(info,cap,mode,attempts,kicks,width,seed,rich,bucket):
    day=info[0]
    if mode=="state":
        cert,units=state_bound(info,cap,bucket)
    elif mode=="lower":
        cert,units=lower(info,cap,rich)
    else:
        cert,units=tour(info,cap,attempts,kicks,width,seed)
    return {"day":day,"kind":mode,"requested_capacity":cap,"units":units,**cert}


def summarize(rows,info):
    by_day={}
    for row in rows:
        day,kind,cap=row["day"],row["kind"],row["capacity"]
        item=info[day]
        units={"lower":lower_replay,"state":state_score,"tour":tour_replay}[kind](item,row)
        assert units==row["units"]
        b=bike_count(item[3])
        s=by_day.setdefault(day,{"day":day,"bikes":b,"capacity_lower":1,"capacity_upper":None})
        if kind!="tour" and units>SHIFT_UNITS and cap+1>s["capacity_lower"]:
            s["capacity_lower"]=cap+1
            s["infeasible_at"]=cap
            s["lower_time_units"]=units
            s["lower_hours_at_infeasible_capacity"]=round(units/90000,6)
        if kind=="tour" and units<=SHIFT_UNITS and (
                s["capacity_upper"] is None or cap<s["capacity_upper"] or
                (cap==s["capacity_upper"] and units<s["upper_time_units"])):
            s["capacity_upper"]=cap
            s["upper_time_units"]=units
            s["upper_hours_at_feasible_capacity"]=round(units/90000,6)
        if s["capacity_upper"] is not None:
            assert s["capacity_lower"]<=s["capacity_upper"]
    for s in by_day.values():
        if s["capacity_lower"]>s["bikes"]:
            s["decision"]="no capacity can fit"
            s["capacity_lower"]=None
        elif s["capacity_lower"]==s["capacity_upper"]:
            s["decision"]="exact minimum"
        elif s["capacity_upper"] is not None:
            s["decision"]="feasible capacity bracket"
        else:
            s["decision"]="lower bound only"
    return list(sorted(by_day.values(),key=lambda s:s["day"]))


def compact(rows,info):
    """Keep one strongest impossible capacity and one smallest proved feasible capacity."""
    summarize(rows,info)
    selected=[]
    for day in sorted(info):
        cases=[r for r in rows if r["day"]==day]
        bad=[r for r in cases if r["kind"]!="tour" and r["units"]>SHIFT_UNITS]
        good=[r for r in cases if r["kind"]=="tour" and r["units"]<=SHIFT_UNITS]
        if bad:
            selected.append(max(bad,key=lambda r:(r["capacity"],r["units"])))
        if good:
            selected.append(min(good,key=lambda r:(r["capacity"],r["units"])))
    return selected


def from_baseline(path,info):
    out=[]
    with ZipFile(path) as z:
        for day,item in info.items():
            rec=json.loads(z.read(day+".json"))
            assert rec["stations"]==item[1]
            for q,p in rec["plans"].items():
                cap=int(q)
                cert=dict(day=day,capacity=cap,kind="lower",cut=p["cut"],dual=p["time_dual"],
                          distance_dual=p["distance_dual"])
                cert["units"]=lower_replay(item,cert)
                out.append(cert)
                events=p["fastest"]
                peak=max(accumulate(v for _,v in events))
                assert peak<=cap
                tour=dict(day=day,capacity=peak,kind="tour",tour=events)
                tour["units"]=tour_replay(item,tour)
                out.append(tour)
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trips",type=Path)
    parser.add_argument("street",type=Path)
    parser.add_argument("witness",type=Path)
    parser.add_argument("--summary",type=Path)
    parser.add_argument("--case",action="append",default=[],help="day:capacity-or-all:lower, state or tour")
    parser.add_argument("--attempts",type=int,default=12)
    parser.add_argument("--kicks",type=int,default=0)
    parser.add_argument("--width",type=int,default=0)
    parser.add_argument("--seed",type=int,default=352)
    parser.add_argument("--rich-cuts",action="store_true")
    parser.add_argument("--bucket",type=int,default=1)
    parser.add_argument("--collect",type=Path,nargs="+",help="compact verified candidate archives")
    parser.add_argument("--baseline",type=Path,help="include archived 10/20/30-bike witnesses")
    args=parser.parse_args()
    info={i[0]:i for i in instances(args.trips,load_metric(args.street))}
    rows=[]
    if args.witness.exists():
        with ZipFile(args.witness) as z:
            rows=json.loads(z.read("witnesses.json"))
            if "source.json" in z.namelist():
                src=json.loads(z.read("source.json"))
                assert src["matrix_sha256"]==hashlib.sha256(args.street.read_bytes()).hexdigest()
                assert src["trip_sha256"]==hashlib.sha256(args.trips.read_bytes()).hexdigest()
                assert src["days"]==sorted({r["day"] for r in rows})
    for path in args.collect or ():
        with ZipFile(path) as z:
            rows.extend(json.loads(z.read("witnesses.json")))
    if args.baseline:
        rows.extend(from_baseline(args.baseline,info))
    for case in args.case:
        day,cap,mode=case.split(":")
        if day.isdigit():
            day=f"2024-04-{int(day):02d}"
        cap=bike_count(info[day][3]) if cap=="all" else int(cap)
        if not (1<=cap<=bike_count(info[day][3]) and mode in ("lower","state","tour")):
            raise ValueError(case)
        new=record(info[day],cap,mode,args.attempts,args.kicks,args.width,args.seed,args.rich_cuts,args.bucket)
        print(day,mode,cap,"effective",new["capacity"],new["units"]/90000,"h",flush=True)
        rows.append(new)
    if args.collect or args.baseline:
        rows=compact(rows,info)
    summary=summarize(rows,info)
    if args.case or args.collect or args.baseline:
        src={"matrix_sha256":hashlib.sha256(args.street.read_bytes()).hexdigest(),
             "trip_sha256":hashlib.sha256(args.trips.read_bytes()).hexdigest(),
             "days":sorted({r["day"] for r in rows})}
        with ZipFile(args.witness,"w") as z:
            for name,content in (("witnesses.json",rows),("source.json",src)):
                zi=ZipInfo(name,(2026,12,10,0,0,0))
                zi.compress_type=ZIP_DEFLATED
                z.writestr(zi,json.dumps(content,separators=(",",":")))
    if args.summary:
        args.summary.write_bytes((json.dumps(summary,indent=2)+"\n").encode())
    if not args.case:
        print(json.dumps(summary,indent=2))


if __name__=="__main__":
    main()

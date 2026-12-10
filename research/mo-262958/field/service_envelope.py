"""Check a speed, stop time and handling time against the verified paired routes."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import instances
from dispatch_audit import replay_day
from street_metric import load_metric
from two_trucks import check_pair


def certificate(trips,street,witness,singles=None):
    rows=[]
    lower={}
    with ZipFile(witness) as z:
        base=ZipFile(singles) if singles else None
        try:
            for info in instances(trips,load_metric(street)):
                day,keys,_,_,depot,dist,_=info
                schedules=json.loads(z.read(day+'.json'))
                if base:
                    for r in replay_day(info,json.loads(base.read(day+'.json'))):
                        joint=(r['lower_time_units']-1500*r['bikes'])//6
                        lower[r['capacity'],day]=(r['lower_truck_m'],r['unavoidable_stops'],joint,2*r['bikes'])
                for q,pair in schedules.items():
                    cap=int(q)
                    check_pair(pair,info,cap)
                    for truck,tour in enumerate(pair,1):
                        nodes=[depot]+[keys.index(name) for name,_ in tour]+[depot]
                        metres=sum(dist[i][j] for i,j in zip(nodes,nodes[1:]))
                        handling_events=sum(abs(qty) for _,qty in tour)
                        rows.append((cap,day,truck,metres,len(tour),handling_events))
        finally:
            if base:
                base.close()
    return rows,lower


def summarize(rows,speed,stop,handling,lower=None):
    if min(speed,stop,handling)<0 or speed==0:
        raise ValueError("speed must be positive and times nonnegative")
    # One metre at one km/h takes 18/5 seconds.
    sec_per_metre=F(18,5)/speed
    for q in sorted({r[0] for r in rows}):
        batch=[(day,truck,D,S,H) for cap,day,truck,D,S,H in rows if cap==q]
        times=[(D*sec_per_metre+S*stop+H*handling,day,truck) for day,truck,D,S,H in batch]
        worst,day,truck=max(times)
        passed=len({r[1] for r in times})-len({day for t,day,_ in times if t>28800})
        result=dict(capacity=q,days_within_shift=passed,total_days=22,worst_day=day,worst_truck=truck,
                   worst_hours=float(worst/3600),uniform_slowdown_limit=str(28800/worst),
                   travel_multiplier_limit=str(min((28800-S*stop-H*handling)/(D*sec_per_metre)
                                                   for _,_,D,S,H in batch)),
                   seconds_per_stop_limit=str(min((28800-D*sec_per_metre-H*handling)/S for _,_,D,S,H in batch)),
                   seconds_per_handling_limit=str(min((28800-D*sec_per_metre-S*stop)/H for _,_,D,S,H in batch)))
        if lower:
            failed=0
            # Every pair yields a concatenated route via its empty depot. Mix
            # three verified lower bounds on total D, S and D+500*S. The
            # coefficients below are nonnegative for any speed/stop tariff.
            lam=min(sec_per_metre,stop/500)
            for (candidate,_),(D,S,J,H) in lower.items():
                if candidate==q:
                    base=sec_per_metre*D+stop*S
                    failed+=int(base+lam*max(0,J-D-500*S)+handling*H>2*28800)
            assert passed+failed<=22
            result['two_trucks_proved_infeasible']=failed
            result['unresolved_days']=22-passed-failed
        yield result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('trips',type=Path)
    p.add_argument('street',type=Path)
    p.add_argument('witness',type=Path)
    p.add_argument('--speed',type=F,default=F(15),help='kilometres per hour')
    p.add_argument('--stop',type=F,default=F(120),help='seconds per station stop')
    p.add_argument('--handling',type=F,default=F(30),help='seconds per bike at one end')
    p.add_argument('--single-witness',type=Path,help='also bound the combined work of both trucks')
    args=p.parse_args()
    rows,bounds=certificate(args.trips,args.street,args.witness,args.single_witness)
    print(json.dumps(list(summarize(rows,args.speed,args.stop,args.handling,bounds)),indent=2))

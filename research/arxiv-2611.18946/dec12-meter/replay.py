"""Battery throughput and peak limits for the OPSD warehouse. All arithmetic is rational."""
import argparse
import csv
from dataclasses import replace
from fractions import Fraction as Q
from io import StringIO
import json
from pathlib import Path
from statistics import median
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dec12-energy"))
from dispatch import Plant, intervals, minimum, simulate


def days():
    with (HERE/"warehouse.csv").open(encoding="ascii") as stream:
        reader=csv.reader(stream)
        next(reader)
        for row in reader:
            if len(row)!=97:
                raise ValueError("Expected 96 quarter hours")
            yield row[0],tuple(Q(int(v),250) for v in row[1:])


def site(values,margin=Q(0),length=Q(1,4),capacity=Q(30),rate=Q(20)):
    return Plant(capacity,rate,rate,capacity/2,values,
                 tuple(x*(1-margin) for x in values),tuple(x*(1+margin) for x in values),
                 (length,)*len(values),Q(9,10),Q(9,10))


def gentle(s,cap,loads):
    """Keep the current energy when possible. Otherwise choose the closest allowed value."""
    viable=intervals(s,cap)
    if viable is None or len(loads)!=len(s.hours):
        raise ValueError("Infeasible cap or wrong input length")
    stored,grid,flows=[s.x],[],[]
    for i,load in enumerate(loads):
        if not s.lo[i]<=load<=s.hi[i]:
            raise ValueError("Demand outside the supplied interval")
        x=stored[-1]
        a=s.draw(i,max(-s.C,load-cap))
        b=s.draw(i,min(s.D,load))
        low,high=viable[i+1]
        y=max(low,x-b,min(x,high,x-a))
        p=s.power(i,x-y)
        if not (low<=y<=high and 0<=y<=s.B and -s.C<=p<=s.D and
                0<=load-p<=cap and s.draw(i,p)==x-y):
            raise ArithmeticError("Infeasible dispatch")
        stored.append(y)
        grid.append(load-p)
        flows.append(p)
    if stored[-1]!=s.x:
        raise ArithmeticError("End condition failed")
    loss=sum((g-d)*h for g,d,h in zip(grid,loads,s.hours))
    return {"stored_kWh":stored,"grid_kW":grid,"battery_kW":flows,"loss_kWh":loss}


def variation(run):
    x=run["stored_kWh"]
    return sum(abs(a-b) for a,b in zip(x,x[1:]))


def check(s,peak,path):
    reference=simulate(s,peak,path)
    closest=gentle(s,peak,path)
    for run in (reference,closest):
        if run["loss_kWh"]!=variation(run)*(1/s.eta_c-s.eta_d)/2:
            raise ArithmeticError("Unexpected loss")
    if variation(closest)>variation(reference):
        raise ArithmeticError("Closest dispatch moved more")
    return reference,closest


def inspect(pair):
    day,values=pair
    s=site(values)
    peak,witness=minimum(s)
    before,after=check(s,peak,values)
    if max(after["grid_kW"])!=peak or intervals(s,peak-Q(1,1000000)) is not None:
        raise ArithmeticError("Incorrect peak")
    envelope=site(values,Q(1,10))
    stress,_=minimum(envelope)
    r1,r2=check(envelope,stress,values)
    check(envelope,stress,envelope.hi)
    check(envelope,stress,envelope.lo)
    hourly=tuple(sum(values[i:i+4])/4 for i in range(0,96,4))
    smooth,_=minimum(site(hourly,length=Q(1)))
    return dict(date=day,import_kWh=sum(values)/4,raw_kW=max(values),cap_kW=peak,
        cause=witness[0],reference_kWh=variation(before),gentle_kWh=variation(after),
        reference_loss_kWh=before["loss_kWh"],gentle_loss_kWh=after["loss_kWh"],
        stress_cap_kW=stress,stress_nominal_reference_kWh=variation(r1),
        stress_nominal_gentle_kWh=variation(r2),hourly_cap_kW=smooth)


def summarize(results):
    def total(k):
        return sum(r[k] for r in results)
    def worst(k):
        return max(results,key=lambda r:r[k])
    raw=worst("raw_kW")
    cap=worst("cap_kW")
    return dict(days=len(results),raw_date=raw["date"],max_raw_kW=raw["raw_kW"],
        cap_date=cap["date"],max_cap_kW=cap["cap_kW"],
        peak_reduction_pct=100*(1-cap["cap_kW"]/raw["raw_kW"]),
        median_reduction_kW=median(r["raw_kW"]-r["cap_kW"] for r in results),
        total_import_kWh=total("import_kWh"),reference_motion_kWh=total("reference_kWh"),
        gentle_motion_kWh=total("gentle_kWh"),reference_loss_kWh=total("reference_loss_kWh"),
        gentle_loss_kWh=total("gentle_loss_kWh"),
        lower_motion_days=sum(r["gentle_kWh"]<r["reference_kWh"] for r in results),
        stress_max_cap_kW=worst("stress_cap_kW")["stress_cap_kW"],
        hourly_max_cap_kW=worst("hourly_cap_kW")["hourly_cap_kW"],
        optimistic_days=sum(r["hourly_cap_kW"]<r["cap_kW"] for r in results),
        inverter_limited_days=sum(r["cause"]=="inverter" for r in results))


def emit(results,verify):
    summary=summarize(results)
    for key,value in summary.items():
        print(key,round(float(value),5) if isinstance(value,Q) else value)
    table=StringIO()
    writer=csv.DictWriter(table,fieldnames=results[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(results)
    for name,content in [("daily.csv",table.getvalue()),
                         ("summary.json",json.dumps(summary,indent=2,default=str)+"\n")]:
        p=HERE/name
        if verify:
            if p.read_text(encoding="ascii")!=content:
                raise ArithmeticError(f"Changed results in {name}")
        else:
            p.write_bytes(content.encode("ascii"))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify",action="store_true")
    parser.add_argument("--workers",type=int,default=1)
    args=parser.parse_args()
    if args.workers<=1:
        results=list(map(inspect,days()))
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            results=list(pool.map(inspect,days(),chunksize=5))
    emit(results,args.verify)

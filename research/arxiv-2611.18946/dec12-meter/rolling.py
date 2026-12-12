"""Rolling-origin warehouse replay using the previous 28 UTC days by slot."""
import csv
from dataclasses import replace
from datetime import date
from fractions import Fraction as Q
from io import StringIO
from statistics import median
import sys
from replay import HERE, days, site, gentle, minimum, intervals, variation

WINDOW=28


def ahead(history):
    if len(history)!=WINDOW:
        raise ValueError("Need a full history window")
    upper=tuple(map(max,zip(*history)))
    s=site(upper)
    s=replace(s,lo=(Q(0),)*len(upper))
    cap,_=minimum(s)
    return s,cap


def observe(s,cap,actual):
    # The next state only depends on the prior plan, previous state and current load.
    clipped=tuple(min(x,h) for x,h in zip(actual,s.hi))
    dispatch=gentle(s,cap,clipped)
    grid=tuple(x-p for x,p in zip(actual,dispatch["battery_kW"]))
    excess=tuple(max(Q(),x-h) for x,h in zip(actual,s.hi))
    for power,over in zip(grid,excess):
        if not 0<=power<=cap+over:
            raise ArithmeticError("Unexpected cap violation")
    if dispatch["stored_kWh"][-1]!=s.x:
        raise ArithmeticError("Charge not restored")
    return grid,excess,dispatch


def use_spare(s,cap,actual):
    # Under excess demand the upper energy bound can become unreachable.
    # In that case stop at the lowest feasible next charge, which minimizes
    # the current import given the requirement of future viability.
    viable=intervals(s,cap)
    if viable is None:
        raise ArithmeticError("Planned limit is infeasible")
    stored=[s.x]
    grid=[]
    for i,d in enumerate(actual):
        l,u=viable[i+1]
        x=stored[-1]
        physical=x-s.draw(i,min(d,s.D))
        target=x-s.draw(i,max(-s.C,d-cap))
        y=max(l,physical,min(x,u,target))
        p=s.power(i,x-y)
        over=max(Q(),d-s.hi[i])
        if not (l<=y<=u and 0<=y<=s.B and -s.C<=p<=s.D and
                0<=d-p<=cap+over and x-y==s.draw(i,p)):
            raise ArithmeticError("Invalid step")
        if d-p>cap and y!=max(l,physical):
            raise ArithmeticError("Unused feasible discharge during a breach")
        grid.append(d-p)
        stored.append(y)
    if stored[-1]!=s.x:
        raise ArithmeticError("Daily reset failed")
    return grid,variation({"stored_kWh":stored})


def evaluate(records):
    for i in range(WINDOW,len(records)):
        day,loads=records[i]
        if (date.fromisoformat(day)-date.fromisoformat(records[i-WINDOW][0])).days!=WINDOW:
            raise ValueError("Missing days")
        s,cap=ahead([x for _,x in records[i-WINDOW:i]])
        grid,excess,out=observe(s,cap,loads)
        spare,motion=use_spare(s,cap,loads)
        optimum,_=minimum(site(loads))
        if max(spare)<optimum:
            raise ArithmeticError("Beat the perfect-foresight optimum")
        if max(grid)<optimum:
            raise ArithmeticError("Beat the perfect-foresight optimum")
        yield dict(date=day,raw_kW=max(loads),limit_kW=cap,grid_kW=max(grid),
                   over_kW=max(Q(),max(grid)-cap),oracle_kW=optimum,
                   hours_outside=sum(x>0 for x in excess)*Q(1,4),
                   slots_over=sum(g>cap for g in grid),motion_kWh=variation(out),
                   loss_kWh=out["loss_kWh"],max_excess_kW=max(excess),
                   spare_kW=max(spare),spare_over_kW=max(Q(),max(spare)-cap),
                   spare_slots=sum(g>cap for g in spare),spare_motion_kWh=motion)


def summarize(rows):
    raw=max(r["raw_kW"] for r in rows)
    achieved=max(r["grid_kW"] for r in rows)
    return dict(days=len(rows),slots=96*len(rows),raw_kW=raw,grid_kW=achieved,
      peak_reduction_pct=100*(1-achieved/raw),
      foresight_kW=max(r["oracle_kW"] for r in rows),
      outside_days=sum(r["hours_outside"]>0 for r in rows),
      limit_missed_days=sum(r["over_kW"]>0 for r in rows),
      limit_missed_slots=sum(r["slots_over"] for r in rows),
      worst_miss_kW=max(r["over_kW"] for r in rows),
      higher_peak_days=sum(r["grid_kW"]>r["raw_kW"] for r in rows),
      lower_peak_days=sum(r["grid_kW"]<r["raw_kW"] for r in rows),
      median_reduction_kW=median(r["raw_kW"]-r["grid_kW"] for r in rows),
      loss_kWh=sum(r["loss_kWh"] for r in rows),
      spare_max_kW=max(r["spare_kW"] for r in rows),
      spare_missed_days=sum(r["spare_over_kW"]>0 for r in rows),
      spare_missed_slots=sum(r["spare_slots"] for r in rows),
      spare_worst_miss_kW=max(r["spare_over_kW"] for r in rows),
      spare_higher_days=sum(r["spare_kW"]>r["raw_kW"] for r in rows),
      spare_lower_days=sum(r["spare_kW"]<r["raw_kW"] for r in rows),
      spare_loss_kWh=sum(r["spare_motion_kWh"] for r in rows)*Q(19,180))


if __name__=="__main__":
    rows=list(evaluate(list(days())))
    for key,x in summarize(rows).items():
        print(key,round(float(x),6))
    output=StringIO()
    writer=csv.DictWriter(output,fieldnames=rows[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path=HERE/"rolling.csv"
    if "--verify" in sys.argv:
        if path.read_text(encoding="ascii")!=output.getvalue():
            raise ArithmeticError("Changed rolling results")
    else:
        path.write_bytes(output.getvalue().encode("ascii"))

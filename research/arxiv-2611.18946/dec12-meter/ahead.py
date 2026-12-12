"""Choose every battery power command before the day starts, then score it."""
import csv
from io import StringIO
from dataclasses import replace
from fractions import Fraction as Q
import sys
from replay import HERE,days,site,minimum,intervals,variation
from rolling import WINDOW


def schedule(history):
    if len(history)!=WINDOW:
        raise ValueError("Unexpected window")
    upper=tuple(map(max,zip(*history)))
    lower=tuple(map(min,zip(*history)))
    s=replace(site(upper),lo=lower)
    observed,_=minimum(s)
    # The additional instantaneous constraint is hi-cap <= lo. All other
    # backward endpoint recurrences coincide with the observation model.
    cap=max(observed,max(h-l for h,l in zip(upper,lower)))
    viable=intervals(s,cap)
    if viable is None:
        raise ArithmeticError("No fixed plan")
    energy=[s.x]
    commands=[]
    for i,(low,high) in enumerate(zip(lower,upper)):
        x=energy[-1]
        l,u=viable[i+1]
        a=s.draw(i,max(-s.C,high-cap))
        b=s.draw(i,min(s.D,low))
        y=max(l,x-b,min(x,u,x-a))
        p=s.power(i,x-y)
        if not (0<=y<=s.B and l<=y<=u and -s.C<=p<=s.D and
                0<=low-p<=high-p<=cap and x-y==s.draw(i,p)):
            raise ArithmeticError("Ineligible schedule")
        energy.append(y)
        commands.append(p)
    if energy[-1]!=s.x:
        raise ArithmeticError("Last charge differs")
    return lower,upper,cap,tuple(commands),variation({"stored_kWh":energy})


def evaluate(records):
    for i in range(WINDOW,len(records)):
        low,high,cap,commands,motion=schedule([data for _,data in records[i-WINDOW:i]])
        day,loads=records[i]
        grid=[]
        for d,p,l,h in zip(loads,commands,low,high):
            if not -max(0,l-d)<=d-p<=cap+max(0,d-h):
                raise ArithmeticError("Deviation bound failed")
            grid.append(d-p)
        yield dict(date=day,raw_kW=max(loads),limit_kW=cap,grid_kW=max(grid),
                   over_kW=max(Q(),max(grid)-cap),above=sum(g>cap for g in grid),
                   export_slots=sum(g<0 for g in grid),export_kWh=sum(max(0,-g) for g in grid)/4,
                   motion_kWh=motion,loss_kWh=motion*Q(19,180))


if __name__=="__main__":
    rows=list(evaluate(list(days())))
    for key in ["raw_kW","grid_kW","over_kW"]:
        print(key,round(float(max(r[key] for r in rows)),6))
    for key in ["above","export_slots","export_kWh","loss_kWh"]:
        print(key,round(float(sum(r[key] for r in rows)),6))
    print("Days over",sum(r["above"]>0 for r in rows),"lower",sum(r["grid_kW"]<r["raw_kW"] for r in rows),
          "higher",sum(r["grid_kW"]>r["raw_kW"] for r in rows))
    output=StringIO()
    writer=csv.DictWriter(output,fieldnames=rows[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path=HERE/"ahead.csv"
    if "--verify" in sys.argv:
        if path.read_text(encoding="ascii")!=output.getvalue():
            raise ArithmeticError("Changed day-ahead results")
    else:
        path.write_bytes(output.getvalue().encode("ascii"))

"""Lagged setpoints use the last completed interval and no current average."""
import csv
from fractions import Fraction as Q
from io import StringIO
import sys
from replay import HERE,days,site,variation
from rolling import WINDOW

# A sensitivity sweep, not a trained or recommended dispatch setting.
TARGETS=(60,70,80,90,100)


def run_day(loads,previous_last,goal,defer=False):
    # Only length and equipment parameters are used before measuring a slot.
    s=site((Q(),)*96)
    state=[s.x]
    grid=[]
    for i in range(96):
        x=state[-1]
        p0=min(s.D,max(-s.C,previous_last-goal))
        if defer:
            # Block daytime recharge. Spread the deficit over four hours after
            # 20:00 UTC, reserving that time for recharge only.
            p0=max(Q(),p0) if i<80 else (x-s.x)*4/(s.eta_c*(96-i))
        y=x-s.draw(i,p0)
        # Leave enough slots to replenish before the end, even at max charge rate.
        floor=max(0,s.x-(95-i)*s.eta_c*s.C/4)
        y=max(floor,min(s.x,y))
        p=s.power(i,x-y)
        if not (0<=y<=s.B and -s.C<=p<=s.D and x-y==s.draw(i,p)):
            raise ArithmeticError("Unreachable setpoint")
        # The new meter value becomes available only after choosing p.
        previous_last=loads[i]
        grid.append(previous_last-p)
        state.append(y)
    if state[-1]!=s.x:
        raise ArithmeticError("Daily charge not restored")
    v=variation({"stored_kWh":state})
    return grid,v


def evaluate(data,goal,defer=False):
    for i in range(WINDOW,len(data)):
        day,loads=data[i]
        grid,v=run_day(loads,data[i-1][1][-1],Q(goal),defer)
        yield dict(date=day,goal_kW=goal,defer=int(defer),raw_kW=max(loads),grid_kW=max(grid),
                   export_slots=sum(g<0 for g in grid),export_kWh=sum(max(0,-g) for g in grid)/4,
                   loss_kWh=v*Q(19,180),above=sum(g>goal for g in grid))


def summary(rows):
    return dict(goal=rows[0]["goal_kW"],peak=max(r["grid_kW"] for r in rows),
      export_slots=sum(r["export_slots"] for r in rows),
      export_kWh=sum(r["export_kWh"] for r in rows),
      loss_kWh=sum(r["loss_kWh"] for r in rows),
      days_lower=sum(r["grid_kW"]<r["raw_kW"] for r in rows),
      days_higher=sum(r["grid_kW"]>r["raw_kW"] for r in rows),
      days_above=sum(r["above"]>0 for r in rows),
      raw_days_above=sum(r["raw_kW"]>r["goal_kW"] for r in rows))


if __name__=="__main__":
    records=list(days())
    out=[]
    for goal in TARGETS:
        for defer in (False,True):
            rows=list(evaluate(records,goal,defer))
            s=summary(rows)
            out.extend(rows)
            print("defer",defer,{k:round(float(v),3) for k,v in s.items()})
    stream=StringIO()
    writer=csv.DictWriter(stream,fieldnames=out[0],lineterminator="\n")
    writer.writeheader()
    writer.writerows(out)
    path=HERE/"lag.csv"
    if "--verify" in sys.argv:
        if path.read_text(encoding="ascii")!=stream.getvalue():
            raise ArithmeticError("Changed lagged results")
    else:
        path.write_bytes(stream.getvalue().encode("ascii"))

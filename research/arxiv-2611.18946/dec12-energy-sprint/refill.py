"""Maximize the next stored energy while preserving the planned import cap."""
from fractions import Fraction as Q
from dataclasses import replace
from io import StringIO
from pathlib import Path
import csv
import sys
from reserve_start import HERE,days,ahead,WINDOW,minimum,intervals


def possible(s,cap,loads,plan):
    """Independent backwards feasibility check on the entire realized trajectory."""
    lo=hi=s.x
    for i in reversed(range(len(loads))):
        d=loads[i]
        a=s.draw(i,max(-s.C,d-cap))
        b=s.draw(i,min(d,s.D))
        if a>b:
            return False
        u,v=plan[i]
        lo=max(u,lo+a)
        hi=min(v,hi+b)
        if lo>hi:
            return False
    return lo<=s.x<=hi


def refill(s,cap,loads):
    if any(s.lo) or any(d<0 for d in loads) or len(loads)!=len(s.hi):
        raise ValueError("Expected zero forecast floors and nonnegative loads")
    plan=intervals(s,cap)
    if plan is None or any(u!=s.x for _,u in plan):
        raise ArithmeticError("Expected a constant upper charge")
    x=s.x
    grid=[]
    moved=Q(0)
    for i,d in enumerate(loads):
        l,u=plan[i+1]
        a=s.draw(i,max(-s.C,d-cap))
        b=s.draw(i,min(d,s.D))
        y=max(l,x-b,min(u,x-a))
        p=s.power(i,x-y)
        if not (0<=d-p<=cap+max(0,d-s.hi[i]) and l<=y<=u and -s.C<=p<=s.D
                and s.draw(i,p)==x-y):
            raise ArithmeticError("Physical limits violated")
        grid.append(d-p)
        moved+=abs(x-y)
        x=y
    if x!=s.x or (max(grid)<=cap)!=possible(s,cap,loads,plan):
        raise ArithmeticError("End charge or feasibility mismatch")
    loss=sum(h*(g-d) for h,g,d in zip(s.hours,grid,loads))
    if loss!=moved*(1/s.eta_c-s.eta_d)/2:
        raise ArithmeticError("Loss mismatch")
    return grid,loss


def evaluate(records):
    for i in range(WINDOW,len(records)):
        day,actual=records[i]
        s,c=ahead([x for _,x in records[i-WINDOW:i]])
        f=replace(s,x=s.B)
        row={"date":day,"raw_kW":max(actual)}
        for label,model,peak in (("half",s,c),("reserve",f,c),("retarget",f,minimum(f)[0])):
            g,l=refill(model,peak,actual)
            row[label+"_target"]=peak
            row[label+"_peak"]=max(g)
            row[label+"_miss_slots"]=sum(v>peak for v in g)
            row[label+"_loss"]=l
        yield row


if __name__=="__main__":
    rows=list(evaluate(list(days())))
    out=StringIO()
    writer=csv.DictWriter(out,fieldnames=rows[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path=HERE/"refill.csv"
    if "--verify" in sys.argv:
        if path.read_text(encoding="ascii")!=out.getvalue():
            raise ArithmeticError("Changed replay")
    else:
        path.write_bytes(out.getvalue().encode("ascii"))
    for label in ("half","reserve","retarget"):
        slots=[r[label+"_miss_slots"] for r in rows]
        worst=max(rows,key=lambda r:r[label+"_peak"])
        losses=sum(r[label+"_loss"] for r in rows)
        print(label,"days",sum(k>0 for k in slots),"slots",sum(slots),
              "peak",float(worst[label+"_peak"]),worst["date"],"loss",float(losses))

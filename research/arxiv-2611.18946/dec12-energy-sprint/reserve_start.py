"""Replay three battery starting-reserve policies with identical forecasts."""
from pathlib import Path
from fractions import Fraction as Q
from dataclasses import replace
from io import StringIO
import csv
import sys
from statistics import median
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"dec12-meter"))
from rolling import ahead,use_spare,days,minimum,intervals,WINDOW
from datetime import date

def evaluate(records):
    for n in range(WINDOW,len(records)):
        day,actual=records[n]
        if (date.fromisoformat(day)-date.fromisoformat(records[n-WINDOW][0])).days!=WINDOW:
            raise ValueError("Non-consecutive days")
        half,c1=ahead([v for _,v in records[n-WINDOW:n]])
        full=replace(half,x=half.B)
        c2,_=minimum(full)
        if c2>c1: raise ArithmeticError("Higher cap at full start")
        row={"date":day,"raw_kW":max(actual)}
        for label,site,cap in [("half",half,c1),("reserve",full,c1),("retarget",full,c2)]:
            grid,v=use_spare(site,cap,actual)
            if label!="reserve" and intervals(site,cap-Q(1,1000000)) is not None:
                raise ArithmeticError("Cap not tight")
            row[label+"_target"]=cap
            row[label+"_peak"]=max(grid)
            row[label+"_miss_slots"]=sum(g>cap for g in grid)
            row[label+"_loss"]=v*Q(19,180)
        yield row

if __name__=="__main__":
    rows=list(evaluate(list(days())))
    if len(rows)!=256: raise ValueError("Unexpected sample size")
    out=StringIO()
    w=csv.DictWriter(out,fieldnames=rows[0].keys(),lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    p=HERE/"reserve.csv"
    if "--verify" in sys.argv:
        if p.read_text(encoding="ascii")!=out.getvalue():raise ArithmeticError("Changed replay")
    else:p.write_bytes(out.getvalue().encode("ascii"))
    for label in ("half","reserve","retarget"):
        missed=[r for r in rows if r[label+"_miss_slots"]]
        peak=max(rows,key=lambda r:r[label+"_peak"])
        print(label,"days over",len(missed),"slots over",sum(r[label+"_miss_slots"] for r in rows),
              "peak",float(peak[label+"_peak"]),peak["date"],"loss",float(sum(r[label+"_loss"] for r in rows)),
              "median target",float(median(r[label+"_target"] for r in rows)))
        print("lower",sum(r[label+"_peak"]<r["half_peak"] for r in rows),
              "higher",sum(r[label+"_peak"]>r["half_peak"] for r in rows))

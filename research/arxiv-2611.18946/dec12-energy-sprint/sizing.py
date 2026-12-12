"""Size a fully charged store against a fixed limit on historical imports."""
from fractions import Fraction as Q
from dataclasses import replace
import csv
from io import StringIO
from pathlib import Path
import sys
from reserve_start import days,WINDOW,intervals
from replay import site

HERE=Path(__file__).resolve().parent
B=Q(2719,450)
D=Q("13.312")


def run(values,capacity=B,discharge=D):
    """Act using the current net demand and stored energy alone."""
    x=capacity
    grid=[]
    states=[x]
    for demand in values:
        if demand>100:
            p=demand-100
            x-=p*Q(5,18)
        else:
            charge=min(100-demand,Q(20),(capacity-x)*Q(40,9))
            p=-charge
            x+=charge*Q(9,40)
        if not (0<=x<=capacity and -20<=p<=discharge and 0<=demand-p<=100):
            raise ArithmeticError("Cap, rating or charge violation")
        grid.append(demand-p)
        states.append(x)
    if x!=capacity:
        raise ArithmeticError("Charge not restored by midnight")
    return grid,states


def evaluate():
    records=list(days())[WINDOW:]
    if len(records)!=256 or max(max(v) for _,v in records)!=100+D:
        raise ArithmeticError("Unexpected data")
    witness=dict(records)["2017-06-22"][49:53]
    if witness!=tuple(map(Q,["101.5","112.628","105.684","101.94"])):
        raise ArithmeticError("Changed energy witness")
    if sum(d-100 for d in witness)*Q(5,18)!=B:
        raise ArithmeticError("Energy bound differs")
    for day,values in records:
        grid,states=run(values)
        # Cross-check with the project's backward feasibility solver.
        s=replace(site(values),B=B,x=B,D=D)
        if intervals(s,Q(100)) is None:
            raise ArithmeticError("Independent solver found infeasibility")
        if day=="2017-06-22":
            small=B-Q(1,10**6)
            if intervals(replace(s,B=small,x=small),Q(100)) is not None:
                raise ArithmeticError("Lower energy test failed")
        if day=="2017-06-15":
            if intervals(replace(s,D=D-Q(1,10**6)),Q(100)) is not None:
                raise ArithmeticError("Lower discharge test failed")
        yield dict(date=day,raw_kW=max(values),grid_kW=max(grid),
                   minimum_kWh=min(states),ending_kWh=states[-1],
                   loss_kWh=(sum(grid)-sum(values))/4)


if __name__=="__main__":
    rows=list(evaluate())
    output=StringIO()
    writer=csv.DictWriter(output,fieldnames=rows[0].keys(),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path=HERE/"sizing.csv"
    if "--verify" in sys.argv:
        if path.read_text(encoding="ascii")!=output.getvalue():
            raise ArithmeticError("Sizing results changed")
    else:
        path.write_bytes(output.getvalue().encode("ascii"))
    print(len(rows),"days, max grid",max(r["grid_kW"] for r in rows),"kW",
          "loss",float(sum(r["loss_kWh"] for r in rows)),"kWh")
    print("Minimum usable energy",B,"kWh. Minimum discharge",float(D),"kW.")

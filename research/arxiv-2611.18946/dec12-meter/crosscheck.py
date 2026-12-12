"""Independent numerical linear programs for the offline and fixed-schedule models."""
from pathlib import Path
import csv
from fractions import Fraction as Q
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from replay import HERE,days
from rolling import WINDOW

# For the tested 30 kWh / 20 kW equipment only.
def optimize(low,high,limit=None):
    n=len(high)
    P=n+1
    size=n+2+(n if limit is not None else 0)
    idx=[]
    cols=[]
    coeff=[]
    b=[]
    def add(lhs,rhs):
        for k,v in lhs.items():
            idx.append(len(b))
            cols.append(k)
            coeff.append(v)
        b.append(float(rhs))
    for i,(l,h) in enumerate(zip(low,high)):
        # a = stored energy before minus after. It must dominate BOTH linear
        # lower bounds and be small enough to avoid exporting at low demand.
        add({i:-1,i+1:1},.25*.9*20)
        for gain in (.25*.9,.25/.9):
            add({i:-1,i+1:1,P:-gain},-gain*float(h))
        add({i:1,i+1:-1},.25/.9*min(20,float(l)))
        if limit is not None:
            for sign in (1,-1):
                add({i:sign,i+1:-sign,P+1+i:-1},0)
    bounds=[(15,15)]+[(0,30)]*(n-1)+[(15,15)]
    obj=[0.]*(n+1)
    if limit is None:
        obj.append(1.)
        bounds.append((0,None))
    else:
        obj+=[0.]+[1.]*n
        bounds+=[(float(limit),float(limit))]+[(0,None)]*n
    matrix=coo_matrix((coeff,(idx,cols)),shape=(len(b),size)).tocsr()
    result=linprog(obj,A_ub=matrix,b_ub=b,bounds=bounds,method="highs")
    if not result.success:
        raise ArithmeticError(result.message)
    return result.fun


def table(name):
    with (HERE/name).open() as f:
        return {r["date"]:r for r in csv.DictReader(f)}


if __name__=="__main__":
    offline=table("daily.csv")
    ahead=table("ahead.csv")
    records=list(days())
    errors=[]
    for i,(day,values) in enumerate(records):
        peak=Q(offline[day]["cap_kW"])
        motion=Q(offline[day]["gentle_kWh"])
        errors.append(abs(optimize(values,values)-float(peak)))
        errors.append(abs(optimize(values,values,peak)-float(motion)))
        if i>=WINDOW:
            history=[xs for _,xs in records[i-WINDOW:i]]
            lo=tuple(map(min,zip(*history)))
            hi=tuple(map(max,zip(*history)))
            fixed=Q(ahead[day]["limit_kW"])
            errors.append(abs(optimize(lo,hi)-float(fixed)))
    if len(errors)!=824 or max(errors)>1e-6:
        raise ArithmeticError((len(errors),max(errors)))
    print(len(errors),"independent linear programs passed. Maximum absolute difference",max(errors))

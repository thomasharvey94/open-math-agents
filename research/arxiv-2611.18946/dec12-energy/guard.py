"""Bound a grid overrun without consuming the reserve needed by later slots."""
from fractions import Fraction as F
from dataclasses import replace

from dispatch import command, intervals


def prepare(s):
    """Allow every nonnegative load up to the forecast ceiling in every slot."""
    return replace(s,lo=(F(),)*len(s.lo))


def guarded_step(s, plan, i, current, actual):
    if s.lo[i] != 0 or actual < 0:
        raise ValueError("The guard requires a zero lower bound and nonnegative demand.")
    return command(s,plan,i,current,min(actual,s.hi[i]))


def replay(s,cap,actual,*,spare=True):
    """Apply the same causal rule even on paths outside the forecast band."""
    if any(s.lo):
        raise ValueError("First call prepare(), then recompute the feasible cap.")
    if len(actual)!=len(s.hi):
        raise ValueError("Observed path has the wrong length.")
    plan=intervals(s,cap)
    if plan is None:
        raise ValueError("No guarded policy at this cap and final charge.")
    x=s.x
    stored=[x]
    flows,grid,error=[],[],[]
    for i,d in enumerate(actual):
        p,y=guarded_step(s,plan,i,x,d)
        if spare:
            # Don't spend energy merely to reduce imports below the cap.
            p=min(p,max(F(),d-cap))
            y=x-s.draw(i,p)
        excess=max(F(),d-s.hi[i])
        l,u=plan[i+1]
        if not (l<=y<=u and -s.C<=p<=s.D and 0<=d-p<=cap+excess
                and x-y==s.draw(i,p)):
            raise ArithmeticError("Guarded dispatch violated a constraint.")
        stored.append(y)
        flows.append(p)
        error.append(excess)
        grid.append(d-p)
        x=y
    if x!=s.x:
        raise ArithmeticError("End charge mismatch.")
    return dict(stored_kWh=stored,grid_kW=grid,battery_kW=flows,
                excess_load_kW=error,peak_kW=max(grid),
                peak_ceiling_kW=cap+max(error),
                loss_kWh=sum(-p*h for p,h in zip(flows,s.hours)))

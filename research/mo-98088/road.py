"""Fit weighted Euclidean tree layouts and emit independently checkable bounds."""
import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path

from geometry import branches

import numpy as np
from scipy.optimize import minimize


def oregon():
    with Path(__file__).with_name("oregon.csv").open(encoding="utf-8-sig",newline="") as src:
        rows=list(csv.DictReader(src))
    # Local planar approximation in metres; frozen at 79 km and 111 km per degree.
    return [{"name":r["COUNAME"],"population":int(r["POPULATION"]),
             "location":[round(79000*(Fraction(r["LONGITUDE"])+123)),
                         round(111000*(Fraction(r["LATITUDE"])-Fraction("44.5")))]} for r in rows]


def topologies(n):
    """Grow labelled unrooted binary trees; suppressing the newest leaf inverts a step."""
    if n<2:
        raise ValueError("expected at least two terminals")
    current=[((0,1),)]
    for leaf in range(2,n):
        branch=n+leaf-2
        following=[]
        for tree in current:
            for k,(i,j) in enumerate(tree):
                following.append(tree[:k]+tree[k+1:]+((i,branch),(j,branch),(leaf,branch)))
        current=following
    return current


def bounded_loads(raw,weights,sets):
    """Round loads and shrink by the largest allowed fixed-grid common multiplier."""
    D=10**10
    loads=[[round(float(v)*D) for v in row] for row in raw[:-1]]
    loads.append([-sum(col) for col in zip(*loads)])
    total=sum(weights)
    conditions=[]
    for subset in sets:
        ids=[i for i in range(len(weights)) if subset & (1<<i)]
        mass=sum(weights[i] for i in ids)
        squared=sum(sum(loads[i][k] for i in ids)**2 for k in range(len(loads[0])))
        conditions.append((total**2*squared,mass*(total-mass)*D**4))
    lo,hi=0,D
    while lo<hi:
        mid=(lo+hi+1)//2
        if all(a*mid*mid<=b for a,b in conditions): lo=mid
        else: hi=mid-1
    return {"denominator":D**2,"numerators":[[lo*v for v in row] for row in loads]}


def fit(points,weights,tree):
    n,dim=points.shape
    cuts=branches(tree,n)
    subsets=[s for _,_,s in cuts]
    incidence=np.array([[int(s>>i&1) for i in range(n-1)] for s in subsets],dtype=float)
    normweights=np.array(weights)/sum(weights)
    masses=incidence@normweights[:-1]
    cap=np.sqrt(masses*(1-masses))
    origin=points.mean(axis=0)
    radius=max(1.0,np.ptp(points,axis=0).max())
    fixed=(points-origin)/radius
    nodes=1+max(max(e) for e in tree)
    differences=np.zeros((len(cuts),nodes))
    for e,(i,j,_) in enumerate(cuts):
        differences[e,i],differences[e,j]=-1,1
    constant=differences[:,:n]@fixed
    A=differences[:,n:]
    if nodes>n:
        internal=np.linalg.lstsq(A,-constant,rcond=None)[0]
        for smoothing in (1e-3,2e-5,1e-7,1e-9):
            def loss(flat):
                displacement=constant+A@flat.reshape(-1,dim)
                distance=np.sqrt((displacement**2).sum(axis=1)+smoothing**2)
                return float(cap@distance),(A.T@((cap/distance)[:,None]*displacement)).ravel()
            opt=minimize(loss,internal.ravel(),method="L-BFGS-B",jac=True,
                         options={"maxiter":600,"ftol":1e-15,"gtol":1e-10})
            internal=opt.x.reshape(-1,dim)
    else:
        internal=np.empty((0,dim))
    # Fluxes on cuts are sums of terminal loads. The last load enforces balance.
    direction=(fixed[:-1]-fixed[-1]).ravel()
    def feasible(flat):
        flux=incidence@flat.reshape(-1,dim)
        return cap**2-(flux*flux).sum(axis=1)
    def derivative(flat):
        flux=incidence@flat.reshape(-1,dim)
        return (-2*incidence[:,:,None]*flux[:,None,:]).reshape(len(cuts),-1)
    dual=minimize(lambda q:-float(q@direction),np.zeros_like(direction),jac=lambda q:-direction,
                  constraints=[{"type":"ineq","fun":feasible,"jac":derivative}],
                  method="SLSQP",options={"maxiter":600,"ftol":1e-12})
    q=dual.x.reshape(-1,dim)
    co=np.rint((internal*radius+origin)*10**6).astype(np.int64)
    return {"tree":tree,"internal_micrometres":co.tolist(),
            "loads":bounded_loads(np.vstack((q,-q.sum(axis=0))),weights,subsets)}


def solve(terminals):
    if len(terminals)<2 or any(t["population"]<=0 for t in terminals):
        raise ValueError("positive terminal populations required")
    points=np.array([t["location"] for t in terminals],dtype=float)
    if points.ndim!=2 or not points.shape[1]:
        raise ValueError("locations must have a common positive dimension")
    weights=[t["population"] for t in terminals]
    return {"terminals":terminals,
            "candidates":[fit(points,weights,t) for t in topologies(len(terminals))]}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--terminals",type=Path,help="JSON list of names, positive integer populations and integer-metre locations")
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    terminals=json.loads(args.terminals.read_text(encoding="utf-8")) if args.terminals else oregon()
    if any(type(t["population"]) is not int or any(type(v) is not int for v in t["location"]) for t in terminals):
        raise ValueError("the certificate format requires integer populations and integer-metre locations")
    args.out.write_text(json.dumps(solve(terminals),separators=(",",":"))+"\n",encoding="utf-8")

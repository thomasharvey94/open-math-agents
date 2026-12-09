"""Generate compact checkable trajectory examples from the held-out Silverbox input."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from silverbox import coefficients, data, SCALE_V
from check_path import certified_tube, certify


def decimal(v):
    return f"{v:.12f}"


def make(u,y,model,start,count,substeps,degree=5):
    coeff,ubias,ybias = model
    d,k,g,b = [float(decimal(v)) for v in coeff]
    x0=(y[start]-ybias)/SCALE_V
    v0=(y[start+1]-y[start])/SCALE_V
    state=np.array([float(decimal(x0)),float(decimal(v0))])
    drive=(u[start:start+count+1]-ubias)/SCALE_V
    h=1/substeps
    nodes=[]
    for j in range(count):
        f0,f1=drive[j:j+2]
        def rhs(t,v):
            x,speed=v
            return [speed,g*(f0+(f1-f0)*t)-d*speed-k*x-b*x**3]
        times=np.linspace(0,1,substeps+1)
        trajectory=solve_ivp(rhs,(0,1),state,method="DOP853",t_eval=times,atol=1e-13,rtol=1e-12)
        if not trajectory.success:
            raise ArithmeticError(trajectory.message)
        for t,sol in zip(times[:-1],trajectory.y.T[:-1]):
            nodes.append([*map(decimal,sol),decimal(f0+(f1-f0)*t)])
        state=trajectory.y[:,-1]
    nodes.append([*map(decimal,state),decimal(drive[-1])])
    ceiling=max(abs(float(row[0])) for row in nodes)+.3
    typical_square=float(np.median([float(row[0])**2 for row in nodes]))
    witness={"label":f"SNLS80mV index {start}, {count} sample periods",
             "damping_stiffness_gain_cubic":list(map(decimal,coeff)),
             "h":f"1/{substeps}", "degree":degree,"amplitude_limit":decimal(ceiling),
             "kappa":decimal(np.sqrt(k+1.5*b*ceiling**2)),
             "shear_kappa":decimal(np.sqrt(k+3*b*typical_square-(d/2)**2)),
             "tube_radius":"0.04","nodes":nodes}
    if count<=16:
        certify(witness)
    else:
        del witness["amplitude_limit"]
    certified_tube(witness)
    return witness


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    p.add_argument("output",type=Path)
    scope=p.add_mutually_exclusive_group()
    scope.add_argument("--long",action="store_true",help="generate three longer replayable intervals")
    scope.add_argument("--full",action="store_true",help="certify the entire held-out multisine record")
    args=p.parse_args()
    u,y=data(args.archive)
    model=coefficients(u,y)
    windows = [(4000,12,8),(39000,12,8),(111100,12,8)]
    if args.long:
        windows = [(4000,512,4),(39000,128,4),(111100,256,4)]
    if args.full:
        windows = [(105712,21687,4)]
    cases=[make(u,y,model,*w) for w in windows]
    args.output.write_text(json.dumps(cases,separators=(",",":"))+"\n",encoding="utf8")

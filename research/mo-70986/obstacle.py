"""Solve and certify finite-difference free boundaries with grid point sources."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import argparse
import math

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


Q = 1 << 52


def neighbors(node):
    x,y = node
    return ((x-1,y),(x+1,y),(x,y-1),(x,y+1))


def grid_nodes(half):
    nx,ny = (half,half) if isinstance(half,int) else half
    return tuple(product(range(-nx+1,nx),range(-ny+1,ny)))


def stencil_weights(conductivity):
    x,y = map(F,conductivity)
    if min(x,y)<=0:
        raise ValueError("the two principal permeabilities must be positive")
    return (x,x,y,y)


def build_matrix(nodes,conductivity):
    idx = {v:i for i,v in enumerate(nodes)}
    rows = list(range(len(nodes)))
    cols = rows.copy()
    weights = tuple(map(float,stencil_weights(conductivity)))
    entries = [sum(weights)]*len(rows)
    for i,v in enumerate(nodes):
        for w,weight in zip(neighbors(v),weights):
            if w in idx:
                rows.append(i)
                cols.append(idx[w])
                entries.append(-weight)
    return coo_matrix((entries,(rows,cols)),shape=(len(nodes),len(nodes))).tocsr()


def positive_solve(nodes,masses,step,conductivity=(1,1)):
    """Expand a finite active set monotonically from the forced sites."""
    rhs = np.asarray([float(masses.get(v,0)-step**2) for v in nodes])
    a = build_matrix(nodes,conductivity)
    active = rhs>0
    trial = np.zeros(len(nodes))
    for iteration in range(1,len(nodes)+2):
        ids = np.flatnonzero(active)
        if len(ids):
            trial[ids] = spsolve(a[ids][:,ids],rhs[ids])
        if trial[active].min(initial=0)<-2e-13:
            raise ArithmeticError("monotone active solve gave a negative trial value")
        residual = rhs-a@trial
        extra = (~active)&(residual>2e-14)
        if not extra.any():
            return {nodes[i]:float(trial[i]) for i in ids},iteration
        active |= extra
    raise RuntimeError("active set growth failed to terminate")


@dataclass(frozen=True)
class Certificate:
    residual: F
    value_error: F
    active_margin: F
    inactive_margin: F
    omitted_margin: F
    omitted_margin_upper: F
    ring_flux: F
    ring_flux_error: F
    sign: dict


def exact_audit(trial,masses,step,half,signed=False,conductivity=(1,1)):
    """Check the unique box solution and separately the infinite-grid extension."""
    nodes = set(grid_nodes(half))
    weights = stencil_weights(conductivity)
    nx = half if isinstance(half,int) else half[0]
    diagonal = sum(weights)
    if not set(trial)<=nodes or not set(masses)<=nodes:
        raise ValueError("out-of-box active values or source")
    if not trial:
        raise ValueError("expected a nonempty candidate")
    values = {v:round(Q*u) for v,u in trial.items()}
    if 0 in values.values():
        raise ValueError("a trial active value has zero or unresolved sign")
    sign = {v:(1 if u>0 else -1) for v,u in values.items()}
    if not signed and min(sign.values())<0:
        raise ValueError("a positive-branch trial became negative")

    def sum_neighbors(v):
        return sum(weight*values.get(w,0) for w,weight in zip(neighbors(v),weights))

    def barrier(v):
        # The discrete operator on this polynomial is at least 1
        # after any nonnegative boundary values are replaced by zeros.
        return F(nx**2-v[0]**2,2*weights[0])

    residual = max(abs(F(diagonal*u-sum_neighbors(v),Q)-masses.get(v,0)+sign[v]*step**2)
                   for v,u in values.items())
    corr = {v:residual*barrier(v) for v in values}
    active_margin = min(F(abs(u),Q)-corr[v] for v,u in values.items())

    def inactive_interval(v):
        nominal = masses.get(v,0)+F(sum_neighbors(v),Q)
        radius = sum((weight*corr.get(w,0) for w,weight in zip(neighbors(v),weights)),F(0))
        return nominal-radius,nominal+radius

    def wall_slack(v):
        low,high = inactive_interval(v)
        upper_wall = (step**2-high,step**2-low)
        if not signed:
            return upper_wall
        lower_wall = (low+step**2,high+step**2)
        return tuple(min(a,b) for a,b in zip(upper_wall,lower_wall))

    inactive_margin = min((wall_slack(v)[0] for v in nodes-set(values)),default=step**2)
    omitted = {w for v in values for w in neighbors(v) if w not in nodes}
    omitted_bounds = tuple(wall_slack(v) for v in omitted)
    omitted_margin = min((lo for lo,_ in omitted_bounds),default=step**2)
    omitted_margin_upper = min((hi for _,hi in omitted_bounds),default=step**2)
    ring_flux = sum((F(sum_neighbors(v),Q) for v in omitted),F(0))
    ring_flux_error = sum((weight*corr.get(w,0) for v in omitted
                           for w,weight in zip(neighbors(v),weights)),F(0))
    if not active_margin>0 or inactive_margin<0:
        raise ArithmeticError(f"active set not certified, margins {float(active_margin)}, {float(inactive_margin)}")
    return Certificate(residual,max(corr.values()),active_margin,inactive_margin,
                       omitted_margin,omitted_margin_upper,ring_flux,ring_flux_error,sign)


def solve_case(g,half,signed=False):
    step = F(1,g)
    whole = grid_nodes(half)
    if signed:
        if g%16:
            raise ValueError("the signed example requires a grid multiple of 16")
        h = 3*g//16
        right_masses = {(h,0):F(1)}
        trial,rounds = positive_solve(tuple(v for v in whole if v[0]>0),right_masses,step)
        trial.update({(-x,y):-u for (x,y),u in list(trial.items())})
        masses = {(-h,0):F(-1),(h,0):F(1)}
    else:
        masses = {(0,0):F(1)}
        trial,rounds = positive_solve(whole,masses,step)
    return trial,exact_audit(trial,masses,step,half,signed),rounds


def radial(r):
    R = 1/math.sqrt(math.pi)
    if r>=R:
        return 0.
    return (r**2-R**2)/4-math.log(r/R)/(2*math.pi)


def footprint_squared(active,half,g):
    """Extremal radius of the union of closed squares centered at active nodes."""
    outer = max((2*abs(x)+1)**2+(2*abs(y)+1)**2 for x,y in active)
    inner = min(max(2*abs(x)-1,0)**2+max(2*abs(y)-1,0)**2
                for x,y in product(range(-half,half+1),repeat=2)
                if (x,y) not in active)
    return F(inner,4*g*g), F(outer,4*g*g)


def run_benchmark(grids):
    infinite = {}
    for g,half in grids:
        trial,cert,rounds = solve_case(g,half)
        radii = footprint_squared(trial,half,g)
        inner,outer = map(math.sqrt,radii)
        if cert.omitted_margin>=0:
            if g in infinite:
                old,old_cert = infinite[g]
                assert set(old)==set(trial)
                assert all(abs(F.from_float(u)-F.from_float(old[v]))
                           <= cert.value_error+old_cert.value_error+F(1,Q)
                           for v,u in trial.items())
            else:
                infinite[g] = (trial,cert)
        lo,hi = .16,.48
        # This profile comparison rounds the transcendental continuum values.
        # Separately, value_error is an exact rational bound on the discrete solution.
        profile = max(abs(trial.get((x,y),0.)-radial(math.hypot(x,y)/g))
                      for x,y in product(range(-half+1,half),repeat=2)
                      if lo<=math.hypot(x,y)/g<=hi)
        continuation = ("yes" if cert.omitted_margin>=0 else
                        "no" if cert.omitted_margin_upper<0 else "unresolved")
        print(f"h=1/{g:<3d} box={half/g:.4f} active={len(trial):5d} rounds={rounds:3d} "
              f"radial=[{inner:.6f},{outer:.6f}] error={profile:.3e} "
              f"discrete_bound={float(cert.value_error):.2e} "
              f"inactive={float(cert.inactive_margin):+.2e} "
              f"omitted=[{float(cert.omitted_margin):+.2e},{float(cert.omitted_margin_upper):+.2e}] "
              f"infinite={continuation} flux={float(cert.ring_flux):.3e}",flush=True)


def decimal_enclosure(lower,upper,digits):
    scale = 10**digits

    def format_endpoint(scaled):
        integer,fraction = divmod(abs(scaled),scale)
        sign = "-" if scaled<0 else ""
        return f"{sign}{integer}.{fraction:0{digits}d}"

    low = format_endpoint(math.floor(lower*scale))
    high = format_endpoint(math.ceil(upper*scale))
    return f"[{low},{high}]"


def run_anisotropic():
    g = 64
    step = F(1,g)
    conductivity = (4,1)
    mass = {(0,0):F(1)}
    J = math.sqrt(math.prod(conductivity))
    radius = 1/math.sqrt(math.pi*J)
    # The rectangle includes the predicted unequal axes of the ellipse.
    keep = None
    for name,half in (("rectangle",(56,32)),("wide-square",(56,56)),("small-square",(48,48))):
        nodes = grid_nodes(half)
        trial,rounds = positive_solve(nodes,mass,step,conductivity)
        cert = exact_audit(trial,mass,step,half,conductivity=conductivity)
        if name=="rectangle":
            keep = trial,cert
        if name=="wide-square":
            old,old_cert = keep
            assert set(old)==set(trial)
            assert all(abs(F.from_float(u)-F.from_float(old[v]))
                       <= cert.value_error+old_cert.value_error+F(1,Q)
                       for v,u in trial.items())
        if name=="small-square":
            assert cert.omitted_margin_upper<0
        else:
            assert cert.omitted_margin>=0 and cert.ring_flux==0
        x_extent = F(2*max(abs(x) for x,y in trial)+1,2*g)
        y_extent = F(2*max(abs(y) for x,y in trial)+1,2*g)
        def exact_continuum(r):
            if r>=radius:
                return 0.
            return (r*r-radius*radius)/4-math.log(r/radius)/(2*math.pi*J)
        # Physical annulus measured in the unit-permeability coordinates.
        rvals = ((v,math.hypot(v[0]/2,v[1])/g) for v in nodes)
        profile = max(abs(trial.get(v,0.)-exact_continuum(r)) for v,r in rvals if .12<=r<=.35)
        flux = decimal_enclosure(cert.ring_flux-cert.ring_flux_error,
                                 cert.ring_flux+cert.ring_flux_error,11)
        print(f"{name} h=1/{g} nodes={len(nodes)} active={len(trial)} rounds={rounds} "
              f"x_extent={x_extent} y_extent={y_extent} profile={profile:.6e} "
              f"disc_bound={float(cert.value_error):.3e} "
              f"omitted=[{float(cert.omitted_margin):.6e},{float(cert.omitted_margin_upper):.6e}] "
              f"flux={flux}",flush=True)
    print(f"continuum semiaxes=({2*radius:.8f},{radius:.8f})",flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--signed",action="store_true")
    p.add_argument("--fine",action="store_true")
    p.add_argument("--anisotropic",action="store_true")
    args = p.parse_args()
    if args.anisotropic:
        run_anisotropic()
    elif args.signed:
        for g in (16,32,64):
            trial,cert,rounds = solve_case(g,g,signed=True)
            plus = {v for v,s in cert.sign.items() if s>0}
            assert all((-x,y) in cert.sign and cert.sign[-x,y]==-1 for x,y in plus)
            assert cert.omitted_margin>=0
            print(f"signed h=1/{g} each_phase={len(plus)} rounds={rounds} "
                  f"leftmost+/h={min(x for x,y in plus)} value_bound={float(cert.value_error):.2e} "
                  f"inactive={float(cert.inactive_margin):.3e}",flush=True)
    else:
        grids = [(16,12),(24,18),(32,24),(48,36),(64,48),(64,32),(64,64)]
        if args.fine:
            grids.insert(5,(96,72))
        run_benchmark(grids)


if __name__=="__main__":
    main()

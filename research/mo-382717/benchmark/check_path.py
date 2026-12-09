"""Check a cubic-Hermite Duffing trajectory certificate using rational arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
import json
from pathlib import Path
import sys


def ceil_grid(x, scale=10**12):
    return Q(-(-x*scale//1),scale)


def root_upper(x, scale=10**12):
    n = isqrt((x.numerator*scale**2)//x.denominator)
    return Q(n+(n*n*x.denominator<x.numerator*scale**2),scale)


def multiply(a,b):
    result = [Q(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            result[i+j] += v*w
    return result


@lru_cache(maxsize=10)
def conversion(degree):
    return [[Q(comb(j,k),comb(degree,k)) for k in range(j+1)] for j in range(degree+1)]


def bernstein_range(coeffs):
    control = [sum(v*w for v,w in zip(coeffs,row)) for row in conversion(len(coeffs)-1)]
    return min(control),max(control)


def piece(x0,v0,x1,v1,h,f0,f1,model,degree=3):
    damping,k,g,b = model
    x = [x0, h*v0, 3*(x1-x0)-h*(2*v0+v1), 2*(x0-x1)+h*(v0+v1)]
    if degree==5:
        a0 = h*h*(g*f0-damping*v0-k*x0-b*x0**3)
        a1 = h*h*(g*f1-damping*v1-k*x1-b*x1**3)
        p = x1-x0-h*v0-a0/2
        s = h*(v1-v0)-a0
        a = a1-a0
        x = [x0,h*v0,a0/2,10*p-4*s+a/2,-15*p+7*s-a,6*p-3*s+a/2]
    elif degree!=3:
        raise ValueError("expected a cubic or quintic Hermite path")
    residual = [b*z for z in multiply(multiply(x,x),x)]
    for i,z in enumerate(x):
        residual[i] += k*z
        if i>=1:
            residual[i-1] += damping*i*z/h
        if i>=2:
            residual[i-2] += i*(i-1)*z/h**2
    residual[0] -= g*f0
    residual[1] -= g*(f1-f0)
    return bernstein_range(x), max(map(abs,bernstein_range(residual)))


def certify(example):
    model = tuple(map(Q,example["damping_stiffness_gain_cubic"]))
    damping,k,g,b = model
    h, amplitude, kappa = map(Q,[example["h"],example["amplitude_limit"],example["kappa"]])
    if min(h,kappa,k,amplitude)<=0 or min(damping,b)<0:
        raise ValueError("expected damped hardening model")
    departure = max(abs(k-kappa**2),abs(k+3*b*amplitude**2-kappa**2))
    gamma = damping/2
    rate = root_upper(gamma**2+(departure/(2*kappa))**2)-gamma
    # exp(z) <= (1-z/m)^(-m), for z < m. Round up to fix denominator size.
    m = 16
    if rate*h>=m:
        raise ValueError("shorten each panel")
    growth = ceil_grid((1-rate*h/m)**(-m))
    nodes = [tuple(map(Q,x)) for x in example["nodes"]]
    if len(nodes)<2 or any(len(row)!=3 for row in nodes):
        raise ValueError("expected position, velocity and force at each node")
    error = Q(0)
    max_residual = Q(0)
    for (x0,v0,f0),(x1,v1,f1) in zip(nodes,nodes[1:]):
        interval,rho = piece(x0,v0,x1,v1,h,f0,f1,model,example.get("degree",3))
        magnitude = max(map(abs,interval))
        error = ceil_grid(growth*(error+h*rho))
        if magnitude+error/kappa>=amplitude:
            raise ValueError("computed enclosure leaves assumed amplitude corridor")
        max_residual = max(max_residual,rho)
    return ceil_grid(error/kappa),ceil_grid(max_residual)


def certified_tube(example):
    """Use a damped, sheared energy norm and a local restoring-force enclosure."""
    model = tuple(map(Q,example["damping_stiffness_gain_cubic"]))
    damping,k,g,b = model
    h, kappa, tube = map(Q,[example["h"],example["shear_kappa"],example["tube_radius"]])
    if min(h,kappa,k,tube)<=0 or min(damping,b)<0:
        raise ValueError("expected positive scales and a damped hardening oscillator")
    gamma = damping/2
    nodes = [tuple(map(Q,p)) for p in example["nodes"]]
    if len(nodes)<2 or any(len(p)!=3 for p in nodes):
        raise ValueError("at least two labelled position, velocity and force values required")
    error = peak = Q(0)
    contracting = 0
    for (x0,v0,f0),(x1,v1,f1) in zip(nodes,nodes[1:]):
        (left,right),rho = piece(x0,v0,x1,v1,h,f0,f1,model,example.get("degree",3))
        ymax = max(abs(left),abs(right))
        ymin = max(Q(0),left,-right)
        # With |x-y|<=tube the restoring slope is k+b*(3*y²+3*y*(x-y)+(x-y)²).
        slope_lo = k+b*max(Q(0),3*ymin**2-3*ymax*tube)
        slope_hi = k+b*(3*ymax**2+3*ymax*tube+tube**2)
        mismatch = max(abs(kappa**2+gamma**2-a) for a in (slope_lo,slope_hi))
        rate = -gamma + mismatch/(2*kappa)
        if rate*h>=16:
            raise ValueError("panel too long")
        growth = ceil_grid((1-rate*h/16)**-16)
        new_error = ceil_grid(growth*error+rho*h*max(1,growth))
        # The exact constant-rate majorant is monotone on each panel.
        peak = max(peak,error,new_error)
        if peak/kappa >= tube:
            raise ValueError("phase-space error tube could not be closed")
        contracting += int(rate < 0)
        error = new_error
    return ceil_grid(peak/kappa),ceil_grid(error/kappa),contracting


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("path-witnesses.json")
    for example in json.loads(source.read_text()):
        if "amplitude_limit" in example:
            error,residual = certify(example)
            print(example["label"],"peak voltage error upper bound (mV):",float(error*50),
                  "maximum dimensionless residual:",float(residual))
        if "shear_kappa" in example:
            peak,final,contracting = certified_tube(example)
            print("Sheared energy (mV):",float(peak*50), "peak,", float(final*50),"endpoint;",
                  contracting,"contracting panels out of",len(example["nodes"])-1)

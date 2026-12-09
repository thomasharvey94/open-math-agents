"""Replay a slab residual and a certified flux error using integer arithmetic."""
from fractions import Fraction as Q
import json
from math import lcm
from pathlib import Path
import sys


def verify(witness):
    nx,m,scale=(witness[n] for n in ("space_cells","angle_cells","value_scale"))
    u=witness["intensity_numerators"]
    if not (type(nx) is int and type(m) is int and min(nx,m)>=2 and type(scale) is int and scale>0
            and len(u)==nx and all(len(row)==m and all(type(v) is int for v in row) for row in u)):
        raise ValueError("malformed rectangular intensity grid")
    absorption,eta,left,right=(Q(witness[n]) for n in ("absorption","angular_diffusion","left","right"))
    if absorption<=0 or eta<0:
        raise ValueError("invalid transfer coefficients")
    # Common integer numerator for absorption, diffusion, and |mu|/dz.
    den=lcm(absorption.denominator,eta.denominator,m)
    absorption_n=int(absorption*den)
    face=[int(eta*den)*j*(m-j) for j in range(m+1)]
    if (left*scale).denominator!=1 or (right*scale).denominator!=1:
        raise ValueError("boundary intensity not on witness grid")
    gleft,gright=int(left*scale),int(right*scale)
    residual=weighted=Q(0)
    incoming=outgoing=0
    for j in range(m):
        signed=2*j+1-m
        stream=abs(signed)*(den//m)*nx
        row_margin_max=interior_max=0
        for i,row in enumerate(u):
            x=row[j]
            v=absorption_n*x
            if j:
                v+=face[j]*(x-row[j-1])
            if j+1<m:
                v+=face[j+1]*(x-row[j+1])
            at_face=(signed>0 and i==0) or (signed<0 and i==nx-1)
            if stream:
                if at_face:
                    up=gleft if signed>0 else gright
                else:
                    up=u[i-1 if signed>0 else i+1][j]
                v+=stream*(x-up)
            if at_face:
                row_margin_max=max(row_margin_max,abs(v))
            else:
                interior_max=max(interior_max,abs(v))
        residual=max(residual,Q(max(row_margin_max,interior_max),den*scale))
        weighted=max(weighted,Q(interior_max,scale*absorption_n),
                     Q(row_margin_max,scale*(absorption_n+stream)))
        if signed:
            incoming+=abs(signed)*(gleft if signed>0 else gright)
            outgoing+=abs(signed)*(u[-1][j] if signed>0 else u[0][j])
    normalization=Q(2,m*m*scale)
    flux=normalization*outgoing
    flux_error=Q(2*sum(abs(2*j+1-m) for j in range(m)),m*m)*weighted
    absorption_balance=2*absorption*Q(sum(map(sum,u)),nx*m*scale)
    return {"max_residual":residual,"max_intensity_error":weighted,"outgoing_flux":flux,
            "flux_error":flux_error,"balance_defect":abs(normalization*(incoming-outgoing)-absorption_balance)}


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("witness.json")
    for case in json.loads(path.read_text()):
        print(case["space_cells"],case["angle_cells"],{k:float(v) for k,v in verify(case).items()})

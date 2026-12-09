"""Validate against analytic manufactured data, separate sparse solves and flux certificates."""
from fractions import Fraction
import json
from pathlib import Path
import numpy as np
from slab import coefficients, reference, solve
from check_witness import verify


def manufactured(nx,m):
    mu=(2*np.arange(m)+1-m)/m
    z=((np.arange(nx)+.5)/nx)[:,None]
    spatial=1+z+z*z
    angular=1+mu+mu*mu
    exact=spatial*angular
    # eta=sigma=1, q=mu*f_z - [(1-mu²)f_mu]_mu + f.
    source=mu*(1+2*z)*angular-spatial*(2-2*mu-6*mu**2)+exact
    s=solve(nx,m,left=angular,right=3*angular,source=source)
    # Continuum-derived sup bound: Dz²<=6, Dz<=9, Dmu²<=6, higher angular derivatives zero.
    bound=3/nx + 1.5*(2/m)**2 + 4.5/nx
    error=np.max(abs(s.field-exact))
    assert error < bound+2*s.residual
    return error,bound


def main():
    for n in (16,32,64,128):
        print("manufactured",n,*manufactured(n,n+1))
    cases=[]
    for nx,m,s,e,l,r in [(24,25,"1","1","1","0"),(32,32,"1/50","1/100","1","2")]:
        sigma,eta=map(lambda x:float(Fraction(x)),(s,e))
        args=nx,m,sigma,eta,float(l),float(r)
        fast=solve(*args)
        fixed=solve(*args,method="picard",tol=1e-10)
        independent=reference(*args)
        np.testing.assert_allclose(fast.field,independent,atol=5e-10,rtol=0)
        np.testing.assert_allclose(fixed.field,independent,atol=1e-9,rtol=0)
        mirror=solve(nx,m,sigma,eta,float(r),float(l))
        np.testing.assert_allclose(fast.field,mirror.field[::-1,::-1],atol=5e-10,rtol=0)
        if not (fast.field.min()>=-1e-12 and fast.field.max()<=max(float(l),float(r))+1e-11):
            raise ValueError("discrete maximum principle failed")
        scale=10**12
        case={"space_cells":nx,"angle_cells":m,"absorption":s,"angular_diffusion":e,
              "left":l,"right":r,"value_scale":scale,
              "intensity_numerators":np.rint(fast.field*scale).astype(np.int64).tolist()}
        cases.append(case)
        print("verified",nx,m,"Picard/GMRES",fixed.iterations,fast.iterations,
              {k:float(v) for k,v in verify(case).items()})
    Path(__file__).with_name("witness.json").write_text(json.dumps(cases,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()

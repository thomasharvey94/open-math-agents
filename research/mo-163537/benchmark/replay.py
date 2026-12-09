"""Repeated stiffness edits to a fixed-end, unit-mass spring chain."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh, eigvalsh_tridiagonal
from scipy.sparse.linalg import LinearOperator, eigsh

from ritz_update import enclose


def setup(n,r,angle):
    x = np.arange(1,n+1)[:,None]
    def modes(k):
        return np.sqrt(2/(n+1))*np.sin(x*k*np.pi/(n+1))
    def vals(k):
        return 4*np.sin(k*np.pi/(2*(n+1)))**2
    k = n-np.arange(r)
    l = k-r
    q = np.cos(angle)*modes(k)+np.sin(angle)*modes(l)
    aq = np.cos(angle)*modes(k)*vals(k)+np.sin(angle)*modes(l)*vals(l)
    # A vector orthogonal to Q has at most sin(angle) of its norm in the
    # original leading r-mode subspace. This bounds the complementary Rayleigh quotient.
    b = vals(n-r)+(vals(n)-vals(n-r))*np.sin(angle)**2
    return q,aq,0.,b


def changes(n):
    # Short load/unload sequences on localized bonds, starting from a uniform
    # chain. Each reported edit is the net change relative to the retained snapshot.
    for phase in range(12):
        start = 12+(17*phase)%(n-38)
        bonds = np.array([start,start+1,start+8])
        for strengths in [(0.01,0.,0.),(0.08,-0.02,0.),(0.45,-0.12,0.09),
                          (1.6,0.4,-0.25),(-0.48,-0.25,0.11)]:
            d = np.asarray(strengths)
            yield bonds[d!=0],d[d!=0]


def tri(n,edges,delta):
    diag,off = np.full(n,2.),np.full(n-1,-1.)
    u = np.zeros((n,len(edges)))
    for j,(e,d) in enumerate(zip(edges,delta)):
        u[e,j],u[e+1,j] = 1.,-1.
        diag[e] += d
        diag[e+1] += d
        off[e] -= d
    return diag,off,u


def count_above(x,diagonal_cents,offdiagonal_cents):
    """Exact Sturm count for the rational benchmark chain at a binary64 endpoint."""
    p,q = float(x).as_integer_ratio()
    # Leading determinants of 100*q*(xI-A); sign changes count eigenvalues > x.
    prev2,prev,sign,changes = 1,100*p-int(diagonal_cents[0])*q,1,0
    for i in range(len(diagonal_cents)):
        if i:
            prev2,prev = prev,(100*p-int(diagonal_cents[i])*q)*prev-(int(offdiagonal_cents[i-1])*q)**2*prev2
        if prev:
            new_sign = 1 if prev>0 else -1
            changes += new_sign!=sign
            sign = new_sign
    if prev == 0:
        raise ArithmeticError("test endpoint equals an eigenvalue; use a wider endpoint")
    return changes


def lanczos(diag,off,v):
    count = 0
    def product(x):
        nonlocal count
        count += 1
        y = diag*x
        y[:-1] += off*x[1:]
        y[1:] += off*x[:-1]
        return y
    op = LinearOperator((len(diag),len(diag)),matvec=product,dtype=float)
    vals = eigsh(op,k=2,which="LA",v0=v,tol=1e-10,return_eigenvectors=False)
    return vals[::-1],count


def crossing_test():
    q = np.eye(4)[:,:2]
    aq = q*np.array([7.,6.])
    u = np.eye(4)[:,2:]
    j = np.diag([8.,-2.])
    box = enclose(q,aq,u,j,1.,2.)
    # The previous leading space still yields [7,6]. The updated top is 10,
    # attained by a previously discarded direction. Check both endpoint completions.
    for t,endpoint in [(1.,box.lower),(2.,box.upper)]:
        ref = eigvalsh(np.diag([7.,6.,t+8.,t-2.]))[-2:][::-1]
        assert np.allclose(endpoint,ref,rtol=0,atol=2*box.roundoff_allowance)
    z = np.empty((4,0))
    scalar = enclose(z,z,z,np.empty((0,0)),-2.,3.)
    assert np.all(scalar.lower<=-2.) and np.all(scalar.upper>=3.)
    # A repeated gap edit and a full-rank retained space exercise rank deficiencies.
    exact = enclose(np.eye(4),np.diag([3.,3.,2.,1.]),z,np.empty((0,0)),-3.,9.)
    assert np.allclose(exact.lower,[3.,3.]) and np.allclose(exact.upper,[3.,3.])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    crossing_test()
    n,r,angle = 256,12,0.025
    q,aq,a,b = setup(n,r,angle)
    random_start = np.random.default_rng(163537).standard_normal(n)
    rows = []
    for edges,d in changes(n):
        diag,off,u = tri(n,edges,d)
        box = enclose(q,aq,u,np.diag(d),a,b)
        reference = eigvalsh_tridiagonal(diag,off,select="i",select_range=(n-2,n-1))[::-1]
        assert np.all(box.lower<=reference) and np.all(reference<=box.upper)
        d100,o100 = np.rint(100*diag).astype(int),np.rint(100*off).astype(int)
        for j in range(2):
            assert count_above(box.lower[j],d100,o100)>j
            assert count_above(box.upper[j],d100,o100)<=j
        cold,ncold = lanczos(diag,off,random_start)
        warm,nwarm = lanczos(diag,off,q[:,0]+0.35*q[:,1]+u@d+1e-3*random_start)
        assert np.allclose(cold,reference,rtol=1e-9) and np.allclose(warm,reference,rtol=1e-9)
        rows.append((box,reference,ncold,nwarm))
    # A midpoint of a certified interval incurs at most half its full width.
    width = np.array([np.max(box.upper-box.lower) for box,*_ in rows])
    out = {"chain_masses":n,"retained_modes":r,"rotation_radians":angle,"edits":len(rows),
        "reference_eigenvalues_covered":2*len(rows),
        "bounds_verified_by_exact_sturm_counts":4*len(rows),
        "maximum_reduced_dimension":max(box.reduced_dimension for box,*_ in rows),
        "worst_absolute_width":round(float(np.max(width)),8),
        "cold_matvecs_all_edits":sum(s for _,_,s,_ in rows),
        "warm_matvecs_all_edits":sum(s for _,_,_,s in rows),"thresholds":[]}
    for tol in [1e-4,1e-3,1e-2,0.05,0.2]:
        skip = width<=2*tol
        out["thresholds"].append({"absolute_eigenvalue_tolerance":tol,
            "accepted_without_lanczos":int(sum(skip)),"fallback":int(sum(~skip)),
            "warm_fallback_matvecs":sum(r[3] for use,r in zip(skip,rows) if not use)})
    # Fixed-end systems with positive springs have positive frequencies. The
    # centered explicit integrator is inside its stability region when h²λmax<4.
    # Equalities go to fallback; at the boundary the characteristic root is repeated.
    out["integration_steps"] = []
    for h in (Fraction(3,4),Fraction(17,20),Fraction(19,20),Fraction(1)):
        threshold = 4/(h*h)
        counts = {"certified_inside":0,"certified_outside":0,"inconclusive":0}
        for box,reference,_,_ in rows:
            if Fraction.from_float(float(box.upper[0]))<threshold:
                assert reference[0]<float(threshold)
                counts["certified_inside"] += 1
            elif Fraction.from_float(float(box.lower[0]))>threshold:
                assert reference[0]>float(threshold)
                counts["certified_outside"] += 1
            else:
                counts["inconclusive"] += 1
        out["integration_steps"].append({"time_step":float(h),**counts})
    result = json.dumps(out,indent=2)+"\n"
    if args.output:
        args.output.write_text(result,encoding="utf-8")
    print(result,end="")


if __name__=="__main__":
    main()

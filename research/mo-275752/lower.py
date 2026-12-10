from fractions import Fraction as F
from math import comb

N,Q,H,J=100,990,100000,1000000
W=[495+4*i for i in range(N)]
def loadings(coeff):
    values=[]
    for i in range(N):
        u=F(i,N-1)
        v=sum(c*u**k for k,c in enumerate(coeff))/100000
        values.append(round(v*H))
    return values

def moments(v, hi, degree, missing=W):
    # Raw integer moments of (sum h in missing set, sum v in missing set).
    # Probability mass is stored in units of 1/Q**i after the i-th update.
    n=degree+1
    M=[[int(j==k==0) for k in range(n)] for j in range(3)]
    C=[[comb(k,l) for l in range(k+1)] for k in range(n)]
    for wi,vi,ei in zip(missing,v,hi):
        powers=[ei**k for k in range(n)]
        shifted=[M[0], [a+vi*b for a,b in zip(M[1],M[0])],
                 [a+2*vi*b+vi*vi*c for a,b,c in zip(M[2],M[1],M[0])]]
        other=Q-wi
        M=[[other*m[k]+wi*sum(C[k][l]*powers[k-l]*row[l] for l in range(k+1))
            for k in range(n)] for m,row in zip(M,shifted)]
    return M[2]

def independent_bound(v, degree, upper=False):
    # Bound each h_i=v_i²/(1-v_i²) outwards on a rational mesh.
    h=[F(z*z*J,H*H-z*z) for z in v]
    Hs=[a.__floor__() if upper else a.__ceil__() for a in h]
    C=J+sum(Hs)
    vals=moments(v,Hs,degree+1)
    denom=H**2*Q**N
    diag=F(sum(wi*(H**2-z**2) for wi,z in zip(W,v)),Q*H**2)
    result=diag+sum(F(J*vals[k],denom*C**(k+1)) for k in range(degree+1))
    # D >= 1, so the remainder E[A²(Z/C)^(degree+1)/D] is at most this.
    if upper: result+=F(vals[degree+1],denom*C**(degree+1))
    return result

def robust(v):
    # For arbitrary dependence, Cauchy-Schwarz gives E[A²/D] >= E[A]²/E[D].
    v = [F(z,H) for z in v]
    w = [F(z,Q) for z in W]
    diag = sum(wi*(1-vi*vi) for wi,vi in zip(w,v))
    A = sum(wi*vi for wi,vi in zip(w,v))
    D = 1+sum((1-wi)*vi*vi/(1-vi*vi) for wi,vi in zip(w,v))
    return diag+A*A/D

if __name__=="__main__":
    robust_value=robust(loadings([16057,24598,5516,12947]))
    print("Lower valid for every joint mask distribution:",float(robust_value))
    assert robust_value > F(2018733,10000)
    v=loadings([14957,25033,2680,21147])
    lo,hi=(independent_bound(v,80,upper) for upper in (False,True))
    print("Independent-mask risk for the explicit covariance:",float(lo),float(hi))
    assert F(2100280713,10000000)<lo<=hi<F(2100292157,10000000)
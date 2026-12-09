"""Factor-based graph preconditioning with one extra vertex per nonempty feature."""
from dataclasses import dataclass
from time import perf_counter
import numpy as np
from scipy.sparse import bmat,diags
from scipy.sparse.linalg import LinearOperator,cg,eigsh,splu


@dataclass
class System:
    L: LinearOperator
    shifted: LinearOperator
    lift_inverse: LinearOperator
    degree_inverse: LinearOperator
    shift: float
    size: int
    auxiliary: int
    lift_entries: int
    factor_entries: int
    factor_seconds: float


def operator(n,action):
    return LinearOperator((n,n),matvec=action,rmatvec=action,dtype=float)


def prepare(S,B,relative_shift):
    n,m=S.shape
    if B.shape!=(m,m) or relative_shift<=0 or min(S.data.min(),B.data.min())<0:
        raise ValueError("nonnegative factors and positive shift required")
    if (B-B.T).nnz:
        raise ValueError("symmetric feature coupling required")
    S,B=S.tocsr(),B.tocsr()
    mass=np.asarray(S.sum(axis=0)).ravel()
    r=B@mass
    if min(mass.min(),r.min())<=0:
        raise ValueError("remove empty or isolated features")
    d=S@r
    shift=relative_shift*np.median(d)
    if shift<=0:
        raise ValueError("nonzero median vertex degree required")
    L=operator(n,lambda v:d*v-S@(B@(S.T@v)))
    shifted=operator(n,lambda v:L@v+shift*v)
    G=diags(mass)@B@diags(mass)
    W=S@diags(r)
    latent=(diags(2*mass*r)-G).tocsc()
    graph=bmat([[diags(d+shift),-W],[-W.T,latent]],format="csc")
    start=perf_counter()
    factors=splu(graph)
    seconds=perf_counter()-start
    def precondition(v):
        return factors.solve(np.r_[v,np.zeros(m)])[:n]
    return System(L,shifted,operator(n,precondition),operator(n,lambda v:v/(d+shift)),
                  shift,n,m,graph.nnz,factors.L.nnz+factors.U.nnz,seconds)


def solve(system,b,kind,tol=1e-10):
    inverse={"none":None,"degree":system.degree_inverse,"lift":system.lift_inverse}[kind]
    count=0
    def step(_):
        nonlocal count
        count+=1
    x,info=cg(system.shifted,b,M=inverse,rtol=tol,atol=0,callback=step,maxiter=10000)
    if info:
        raise ArithmeticError(f"conjugate gradient did not converge ({info})")
    residual=np.linalg.norm(system.shifted@x-b)/np.linalg.norm(b)
    return x,count,residual


def eigenpair(system,kind):
    inner=outer=0
    def apply(v):
        nonlocal inner,outer
        x,count,_=solve(system,v,kind,tol=2e-11)
        outer+=1
        inner+=count
        return x
    values,vecs=eigsh(system.L,3,sigma=-system.shift,which="LM",OPinv=operator(system.size,apply),
                      v0=np.random.default_rng(143288).normal(size=system.size),tol=2e-9)
    idx=np.argsort(values)
    lam=values[idx[1]]
    v=vecs[:,idx[1]]
    res=np.linalg.norm(system.L@v-lam*v)
    if abs(values[idx[0]])>1e-7 or lam<=0 or abs(v.sum())>1e-4*np.sqrt(system.size):
        raise ArithmeticError("eigenvalue identification failed")
    return lam,res,outer,inner

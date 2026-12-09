"""Solve the two-way slab by half-range angular line sweeps and an interface iteration."""
from dataclasses import dataclass
import numpy as np
from scipy.linalg import lu_factor, lu_solve
from scipy.linalg.lapack import dgttrf, dgttrs
from scipy.sparse import diags,eye,kron
from scipy.sparse.linalg import gmres,LinearOperator,spsolve


@dataclass
class Result:
    mu: np.ndarray
    field: np.ndarray
    iterations: int
    residual: float
    balance: float


def line_factor(lower, diagonal, upper):
    if len(diagonal)<3:
        dense = np.diag(diagonal)+np.diag(lower,-1)+np.diag(upper,1)
        factor = lu_factor(dense)
        return lambda rhs:lu_solve(factor,rhs)
    *factor, info=dgttrf(lower.copy(),diagonal.copy(),upper.copy())
    if info:
        raise ArithmeticError("singular directional block")
    def solve(rhs):
        value,info=dgttrs(*factor,rhs)
        if info:
            raise ArithmeticError("tridiagonal solve failed")
        return value
    return solve


def coefficients(nx,m,absorption,diffusion):
    if nx<2 or m<2 or absorption<=0 or diffusion<0:
        raise ValueError("expected two or more cells, positive absorption and nonnegative diffusion")
    mu=(2*np.arange(m)+1-m)/m
    faces=np.arange(m+1)
    coupling=diffusion*faces*(m-faces)
    stream=np.abs(mu)*nx
    diag=absorption+stream+coupling[:-1]+coupling[1:]
    return mu,stream,coupling,diag


def solve(nx,m,absorption=1.,diffusion=1.,left=1.,right=0.,source=None,method="gmres",tol=1e-12):
    mu,stream,c,diag=coefficients(nx,m,absorption,diffusion)
    gL=np.broadcast_to(left,(m,)).copy()
    gR=np.broadcast_to(right,(m,)).copy()
    q=np.zeros((nx,m)) if source is None else np.broadcast_to(source,(nx,m)).copy()
    # For odd m the zero ordinate belongs to the second block and has zero streaming.
    cut=int(np.count_nonzero(mu<0))
    positive=line_factor(-c[cut+1:m],diag[cut:],-c[cut+1:m])
    negative=line_factor(-c[1:cut],diag[:cut],-c[1:cut])
    def sweep(interface,inhomogeneous):
        values=np.empty_like(q,dtype=float)
        up=gL[cut:] if inhomogeneous else np.zeros(m-cut)
        for i in range(nx):
            rhs=stream[cut:]*up
            if inhomogeneous:
                rhs+=q[i,cut:]
            rhs[0]+=c[cut]*interface[i]
            up=values[i,cut:]=positive(rhs)
        up=gR[:cut] if inhomogeneous else np.zeros(cut)
        for i in reversed(range(nx)):
            rhs=stream[:cut]*up
            if inhomogeneous:
                rhs+=q[i,:cut]
            rhs[-1]+=c[cut]*values[i,cut]
            up=values[i,:cut]=negative(rhs)
        return values
    forcing=sweep(np.zeros(nx),True)[:,cut-1]
    def apply(v):
        return v-sweep(v,False)[:,cut-1]
    iterations=0
    if method=="gmres":
        def update(_):
            nonlocal iterations
            iterations+=1
        interface,info=gmres(LinearOperator((nx,nx),matvec=apply,dtype=float),forcing,
                             rtol=tol,atol=0,restart=50,callback=update,callback_type="pr_norm")
        if info:
            raise ArithmeticError("interface iteration failed")
    elif method=="picard":
        interface=np.zeros(nx)
        for iterations in range(1,100001):
            new=sweep(interface,True)[:,cut-1].copy()
            if np.max(abs(new-interface))<=tol*absorption/max(c[cut],1.):
                interface=new
                break
            interface=new
        else:
            raise ArithmeticError("iteration limit")
    else:
        raise ValueError("choose gmres or picard")
    u=sweep(interface,True)
    residual=diag*u-q
    residual[:,1:]-=c[1:m]*u[:,:-1]
    residual[:,:-1]-=c[1:m]*u[:,1:]
    residual[1:,cut:]-=stream[cut:]*u[:-1,cut:]
    residual[0,cut:]-=stream[cut:]*gL[cut:]
    residual[:-1,:cut]-=stream[:cut]*u[1:,:cut]
    residual[-1,:cut]-=stream[:cut]*gR[:cut]
    incoming=(mu[cut:]@gL[cut:]-mu[:cut]@gR[:cut])*2/m
    outgoing=(mu[cut:]@u[-1,cut:]-mu[:cut]@u[0,:cut])*2/m
    imbalance=incoming-outgoing+2*np.mean(q-absorption*u)
    return Result(mu,u,iterations,np.max(abs(residual)),imbalance)


def reference(nx,m,absorption,diffusion,left,right):
    mu,stream,c,diag=coefficients(nx,m,absorption,diffusion)
    angular=diags([-c[1:m],diag,-c[1:m]],[-1,0,1])
    M=kron(eye(nx),angular)-kron(diags(np.ones(nx-1),-1),diags(np.maximum(0,mu)*nx))
    M-=kron(diags(np.ones(nx-1),1),diags(np.maximum(0,-mu)*nx))
    rhs=np.zeros((nx,m))
    rhs[0]=np.maximum(0,mu)*nx*left
    rhs[-1]=np.maximum(0,-mu)*nx*right
    return spsolve(M.tocsc(),rhs.ravel()).reshape(nx,m)


if __name__=="__main__":
    # Ganapol & López Pouso (2023), Table 1, 2N=1600, excluding the grazing jump.
    directions=np.array([.2,.4,.6,.8])
    published=np.array([1.166710,.9937393,.9678584,.9747933])
    for nx,m in [(32,32),(64,64),(128,128),(256,256),(512,512)]:
        case=solve(nx,m,.02,.01,1.,2.)
        out=np.interp(directions,case.mu,case.field[-1])
        print(nx,m,"iterations",case.iterations,"max residual",f"{case.residual:.2g}",
              "flux balance",f"{case.balance:.2g}","outgoing",np.round(out,6),
              "largest error vs benchmark",f"{np.max(abs(out-published)):.5g}",flush=True)

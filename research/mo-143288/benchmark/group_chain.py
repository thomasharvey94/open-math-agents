"""Exact group reduction for a synthetic four-million-vertex affinity network.

Each vertex has unit membership in one feature. Positive feature couplings join
neighbors in a chain; the group diagonal creates local cliques. Individual
right-hand sides and residuals are streamed to keep the replay small.
"""
import argparse
from time import perf_counter
import numpy as np
from scipy.linalg import eigh_tridiagonal,solveh_banded


def rhs(first,stop,members):
    index=np.arange(first*members,stop*members,dtype=float)
    return (np.sin(.01937*index)+np.cos(.000117*index)).reshape(-1,members)


def run(groups,members):
    if min(groups,members)<2:
        raise ValueError("at least two groups and vertices per group required")
    start=perf_counter()
    edge=1+np.arange(groups-1)%7
    neighbor=np.r_[edge,0]+np.r_[0,edge]
    diagonal_self=2.
    degree=members*(neighbor+diagonal_self)
    shift=.0001*np.median(degree)
    windows=[(i,min(groups,i+128)) for i in range(0,groups,128)]
    means=np.empty(groups)
    for i,j in windows:
        means[i:j]=rhs(i,j,members).mean(axis=1)
    band=np.zeros((2,groups))
    band[0]=shift+members*neighbor
    band[1,:-1]=-members*edge
    avg=solveh_banded(band,means,lower=True)
    reconstructed_means=np.empty(groups)
    def values(i,j):
        demand=rhs(i,j,members)
        return demand,avg[i:j,None]+(demand-means[i:j,None])/(degree[i:j,None]+shift)
    for i,j in windows:
        _,values_i=values(i,j)
        reconstructed_means[i:j]=values_i.mean(axis=1)
    cross=diagonal_self*reconstructed_means
    cross[:-1]+=edge*reconstructed_means[1:]
    cross[1:]+=edge*reconstructed_means[:-1]
    residual_squared=rhs_squared=0.
    for i,j in windows:
        demand,x=values(i,j)
        residual=(degree[i:j,None]+shift)*x-members*cross[i:j,None]-demand
        residual_squared+=np.sum(residual**2)
        rhs_squared+=np.sum(demand**2)
    lam,V=eigh_tridiagonal(members*neighbor,-members*edge,select="i",select_range=(0,1))
    if not 0<lam[1]<degree.min():
        raise ArithmeticError("lowest positive eigenvalue did not separate from the within-group modes")
    v=V[:,1]
    error=(members*neighbor-lam[1])*v
    error[:-1]-=members*edge*v[1:]
    error[1:]-=members*edge*v[:-1]
    print("original vertices",groups*members,"group unknowns",groups,"expanded affinity entries",
          (3*groups-2)*members**2)
    print("shifted-solve relative residual",np.sqrt(residual_squared/rhs_squared))
    print("Fiedler eigenvalue",lam[1],"eigenvector residual",np.linalg.norm(error),
          "elapsed seconds",round(perf_counter()-start,3))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--groups",type=int,default=40000)
    p.add_argument("--members",type=int,default=100)
    args=p.parse_args()
    run(args.groups,args.members)

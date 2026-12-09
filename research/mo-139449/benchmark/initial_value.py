"""Diagnose amplification from prescribing every direction on the same face."""
import numpy as np
from scipy.linalg import cholesky,eigvalsh
from slab import coefficients


def growth(m,absorption=1.,diffusion=1.):
    if m%2:
        raise ValueError("the zero ordinate instead imposes an algebraic constraint")
    mu,stream,c,diag=coefficients(2,m,absorption,diffusion)
    angular=np.diag(diag-stream)+np.diag(-c[1:m],1)+np.diag(-c[1:m],-1)
    chol=cholesky(angular,lower=True)
    conjugate=-(chol.T/mu)@chol
    eigen=eigvalsh(conjugate)
    if sum(eigen>0)!=m//2 or eigen[-1]<absorption*m:
        raise ValueError("incorrect growing half of initial-value modes")
    return eigen[-1]


if __name__=="__main__":
    for m in (8,16,32,64):
        rate=growth(m)
        print(m,"angle cells: maximal spatial growth rate",round(rate,4),
              "log10 amplification across unit slab",round(rate/np.log(10),2))

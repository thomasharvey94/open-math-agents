"""Independent numerical sanity check of the analytical inequalities."""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.stats import binom
from math import sqrt

for n in [1,2,3,16,32,33,64,95,128]:
    i=np.arange(n+1); z=2*i/n-1
    d=-z*z/2; b=-np.sqrt(i[1:]*(n+1-i[1:]))/(2*n)
    eig,U=eigh_tridiagonal(d,b,select="i",select_range=(0,1))
    p=(2+sqrt(3))/4
    v=np.sqrt(binom.pmf(i,n,p))
    energy=lambda w:np.dot(d,w*w)+2*np.dot(b,w[:-1]*w[1:])
    assert abs(energy(v)+5/8+1/(8*n))<2e-13
    assert -5/8-1/n-1e-12<=eig[0]<=-5/8-1/(8*n)+1e-12
    profile=np.sqrt(1-z*z+2/n)-.5
    assert np.sum((profile*U[:,0])**2)<=7/(4*n)+1e-12
    if n>=32:assert eig[1]-eig[0]<=3*(7/8)**(2*(n//8-1))+1e-12
    print(f"N={n:3}  e0={eig[0]:.10f}  e1-e0={eig[1]-eig[0]:.3g}")


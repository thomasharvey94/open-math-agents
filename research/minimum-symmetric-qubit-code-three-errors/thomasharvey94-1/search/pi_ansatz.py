# Search PI codes inside linear ansatzes x = B y (x = [Re c0, Im c0, Re c1, Im c1]).
import numpy as np, sys, os
from scipy.optimize import least_squares
from multiprocessing import Pool
from pi_search2 import Prob

def basis(n, name):
    d=n+1; I=np.eye(d); Z=np.zeros((d,d)); R=I[::-1]  # R: w -> n-w (X^{\otimes n})
    cols=[]
    def blk(a,b,c,e): return np.vstack([a,b,c,e])
    if name=='real':      B=blk(np.hstack([I,Z]),np.zeros((d,2*d)),np.hstack([Z,I]),np.zeros((d,2*d)))
    elif name=='flip':    B=blk(np.hstack([I,Z]),np.hstack([Z,I]),np.hstack([R,Z]),np.hstack([Z,R]))
    elif name=='fliprl':  B=blk(I,Z,R,Z)
    elif name.startswith('mod'):  # c0 on w%g==r0, complex, c1 = X c0
        g=int(name[3]); r0=int(name[4]); S=np.diag([1.0 if w%g==r0 else 0 for w in range(d)])
        real = name.endswith('r')
        if real: B=blk(S,Z,R@S,Z)
        else: B=blk(np.hstack([S,Z]),np.hstack([Z,S]),np.hstack([R@S,Z]),np.hstack([Z,R@S]))
    else: raise ValueError(name)
    keep=[j for j in range(B.shape[1]) if np.any(B[:,j])]
    return B[:,keep]

def trial(args):
    n,t,name,seed=args
    P=Prob(n,t); B=basis(n,name); rng=np.random.default_rng(seed)
    y0=rng.normal(size=B.shape[1]); y0/=np.linalg.norm(B@y0)/np.sqrt(2)
    f=lambda y:P.f(B@y); j=lambda y:P.jac(B@y)@B
    s=least_squares(f,y0,jac=j,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
    # expected-dimension diagnostic: Jacobian rank at random point
    return n,name,float(np.linalg.norm(s.fun)),B.shape[1],int(np.linalg.matrix_rank(j(y0),tol=1e-9))

if __name__=='__main__':
    t=int(sys.argv[1]); ns=[int(a) for a in sys.argv[2].split(',')]; names=sys.argv[3].split(','); trials=int(sys.argv[4])
    jobs=[(n,t,nm,97*n+s) for n in ns for nm in names for s in range(trials)]
    with Pool(int(os.environ.get('NP','30'))) as p: res=p.map(trial,jobs)
    for n in ns:
        for nm in names:
            v=[r for r in res if r[0]==n and r[1]==nm]
            if not v: continue
            fs=sorted(r[2] for r in v)
            print(t,n,nm,'vars',v[0][3],'jacrank',v[0][4],'best',fs[0],'succ',sum(x<1e-10 for x in fs),'/',len(fs),flush=True)

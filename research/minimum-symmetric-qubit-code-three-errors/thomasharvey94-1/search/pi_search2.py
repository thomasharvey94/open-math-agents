# Numerical search for permutation-invariant qubit codes correcting t errors.
# Symmetric subspace = spin J=n/2; symmetrized Paulis of weight <= 2t span (on it)
# the operators (J+)^D Jz^k and (J-)^D Jz^k with D+k <= 2t.
import numpy as np, sys, os
from scipy.optimize import least_squares
from multiprocessing import Pool

def ops(n, t):
    J = n/2; m = np.arange(J, -J-1, -1); d = len(m)
    Jz = np.diag(m)/J
    Jp = np.zeros((d,d))
    for i in range(1,d):
        mm = m[i]; Jp[i-1,i] = np.sqrt(J*(J+1)-mm*(mm+1))/J
    L = []
    for D in range(0,2*t+1):
        for k in range(0,2*t+1-D):
            if D==0 and k==0: continue
            A = np.linalg.matrix_power(Jp,D) @ np.linalg.matrix_power(Jz,k)
            L.append(A)
            if D>0: L.append(A.T.copy())
    return L, d

class Prob:
    def __init__(s, n, t):
        s.L, s.d = ops(n,t)
        # list of (a,b,coef,A) terms per complex residual
        s.res = [[(0,0,1,None)], [(1,1,1,None)], [(0,1,1,None)]]
        s.const = [1,1,0]
        for A in s.L:
            s.res.append([(0,1,1,A)]); s.const.append(0)
            s.res.append([(0,0,1,A),(1,1,-1,A)]); s.const.append(0)
    def unpack(s,x):
        v = x.reshape(4,s.d); return [v[0]+1j*v[1], v[2]+1j*v[3]]
    def f(s,x):
        c = s.unpack(x); out=[]
        for terms,k in zip(s.res,s.const):
            val = -k
            for a,b,co,A in terms:
                val += co*np.vdot(c[a], c[b] if A is None else A@c[b])
            out.append(val)
        r = np.array(out); return np.concatenate([r.real,r.imag])
    def jac(s,x):
        c = s.unpack(x); d=s.d; R=len(s.res)
        Jc = np.zeros((R,4*d),dtype=complex)
        for i,terms in enumerate(s.res):
            for a,b,co,A in terms:
                Aw = c[b] if A is None else A@c[b]
                Ahu = c[a] if A is None else A.conj().T@c[a]
                # f = u^H A w ; u=c[a], w=c[b]
                Jc[i,2*a*d:(2*a+1)*d] += co*Aw
                Jc[i,(2*a+1)*d:(2*a+2)*d] += co*(-1j)*Aw
                Jc[i,2*b*d:(2*b+1)*d] += co*Ahu.conj()
                Jc[i,(2*b+1)*d:(2*b+2)*d] += co*1j*Ahu.conj()
        return np.vstack([Jc.real,Jc.imag])

def trial(args):
    n,t,seed = args
    P = Prob(n,t); rng=np.random.default_rng(seed)
    x0 = rng.normal(size=4*P.d)/np.sqrt(2*P.d)
    s = least_squares(P.f, x0, jac=P.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=5000)
    return n, seed, float(np.linalg.norm(s.fun))

if __name__=='__main__':
    t=int(sys.argv[1]); ns=[int(a) for a in sys.argv[2].split(',')]; trials=int(sys.argv[3])
    jobs=[(n,t,1000*n+s) for n in ns for s in range(trials)]
    with Pool(int(os.environ.get('NP','30'))) as p:
        res=p.map(trial, jobs)
    for n in ns:
        v=sorted(r[2] for r in res if r[0]==n)
        print(n, 'best', v[0], 'n_success(<1e-10)', sum(x<1e-10 for x in v), '/', len(v), 'median', v[len(v)//2], flush=True)

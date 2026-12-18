# Generate code37.json: numeric solution (spin formulation) -> u variables -> mpmath Newton on G.
import json, sys, numpy as np, mpmath as mp
from fractions import Fraction as Fr
from math import comb, isqrt
from scipy.optimize import least_squares
sys.path.insert(0, sys.argv[1])
import check_pi37 as C
from pi_search2 import Prob
from pi_ansatz import basis
n=37; W=list(range(0,37,4)); m=len(W)
P=Prob(n,3); B=basis(n,'mod40')
rng=np.random.default_rng(0); y0=rng.normal(size=B.shape[1]); y0/=np.linalg.norm(B@y0)/np.sqrt(2)
s=least_squares(lambda y:P.f(B@y),y0,jac=lambda y:P.jac(B@y)@B,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
x=B@s.x; d=n+1; c=x[:d]+1j*x[d:2*d]
scales=[Fr(1,isqrt(comb(n,w))) if w else Fr(1) for w in W]
b=[c[w]/np.sqrt(comb(n,w)) for w in W]; b=[v/b[0] for v in b]
u=[bv/float(sv) for bv,sv in zip(b,scales)]
print('u approx', np.round(u,6))
types,forms=C.build(n,W,scales); polys=[C.dehomog(Q,m) for Q in forms]
nz=[p for p in polys if p]; ch=C.rank_select(nz); G=[nz[i] for i in ch]; N=2*(m-1)
print('rank',len(ch),'N',N)
mp.mp.dps=70
y=[mp.mpf(v.real) for v in u[1:]]+[mp.mpf(v.imag) for v in u[1:]]
def ev(p,v):
    t=mp.mpf(0)
    for k,cf in p.items():
        cf=mp.mpf(cf.numerator)/cf.denominator
        if len(k)==0: t+=cf
        elif len(k)==1: t+=cf*v[k[0]]
        else: t+=cf*v[k[0]]*v[k[1]]
    return t
JR=[C.jac_row(p,N) for p in G]
for it in range(8):
    F=mp.matrix([ev(p,y) for p in G])
    J=mp.matrix(N,N)
    for i,row in enumerate(JR):
        for j,g in enumerate(row):
            J[i,j]=mp.mpf(g[0].numerator)/g[0].denominator+mp.fsum(mp.mpf(cf.numerator)/cf.denominator*y[l] for l,cf in g[1].items())
    dy=mp.lu_solve(J,F); y=[y[i]-dy[i] for i in range(N)]
    print(it, mp.nstr(mp.norm(F),5))
re=['1']+[mp.nstr(v,55,strip_zeros=False) for v in y[:m-1]]
im=['0']+[mp.nstr(v,55,strip_zeros=False) for v in y[m-1:]]
json.dump({'n':n,'support':W,'scales':[str(v) for v in scales],'re_u':re,'im_u':im,'radius':'1e-30',
 'note':'c0 = sum_w scales[w]*u_w*S_w over support, c1 = X^{(x)n} c0; S_w unnormalised Dicke state'},
 open(sys.argv[2],'w'),indent=1)

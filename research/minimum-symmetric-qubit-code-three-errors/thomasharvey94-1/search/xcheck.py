import json, numpy as np, sys
from fractions import Fraction as Fr
from math import comb
from pi_search2 import Prob
D=json.load(open(sys.argv[1])); n=37; d=n+1
c=np.zeros(d,complex)
for w,s,re,im in zip(D['support'],D['scales'],D['re_u'],D['im_u']):
    c[w]=float(Fr(s))*complex(float(Fr(re)),float(Fr(im)))*np.sqrt(comb(n,w))
c/=np.linalg.norm(c)
x=np.concatenate([c.real,c.imag,c[::-1].real,c[::-1].imag])
r=Prob(n,3).f(x); print('spin-model residuals:',len(r),'max',np.abs(r).max())
print('|c_w|^2 =',{w:round(abs(c[w])**2,12) for w in D['support']})

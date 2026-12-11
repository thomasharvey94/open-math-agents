"""Search and exactly verify supporting points for small residual cases."""
from tangent import *
from pathlib import Path
import json
import numpy as np
from scipy.optimize import minimize

def economic(k,q,sign,terms,w,z):
    raw=[(w[i],z[i]) for i in range(1,15)]
    classes=list(dict.fromkeys(raw))
    ns=[raw.count(c) for c in classes]
    key=[0]+[1+classes.index(c) for c in raw]
    cats=Counter(tuple(s.count(0) if j==0 else sum(key[i]==j for i in s) for j in range(1+len(classes))) for s in terms)
    f=lambda point: sum(n*prod(v**e for v,e in zip(point,c)) for c,n in cats.items())
    total=14*q+2*sign
    def objective(x): return -f([q-sign]+list(x))/(len(terms)*q**k)
    res=minimize(objective,[total/14]*len(classes),constraints=[{'type':'eq','fun':lambda x:np.dot(ns,x)-total}],bounds=[(1e-6,total)]*len(classes),method='SLSQP',options={'ftol':1e-15,'maxiter':300})
    if not res.success: print('optimizer',res.message)
    scale=10**6
    center=[round(scale*(q-sign))]+[round(scale*res.x[j-1]) for j in key[1:]]
    val=sum(prod(center[j] for j in s) for s in terms)
    grad=[sum(prod(center[j] for j in s if j!=i) for s in terms if i in s) for i in range(15)]
    upper=((q-sign)*grad[0]+total*max(grad[1:]))**k
    lower=k**k*val**(k-1)*(len(terms)*q**k+sign*(k*len(terms)//15)*q**(k-1))
    print(k,q,sign,"ratio",upper/lower,center,flush=True)
    return upper<=lower,center

def two(k,q,j,terms):
    indices=np.array(terms)
    deriv=[np.array([tuple(t for t in s if t!=i) for s in terms if i in s]) for i in range(15)]
    norm=len(terms)*q**k
    fun=lambda x: -np.prod(x[indices],axis=1).sum()/norm
    jac=lambda x: -np.array([np.prod(x[d],axis=1).sum() for d in deriv])/norm
    x0=np.ones(15)*(q-1/13)
    x0[0],x0[j]=q+1,q-1
    bounds=[(0,None)]*15
    bounds[0],bounds[j]=(q+1,None),(0,q-1)
    res=minimize(fun,x0,jac=jac,constraints=[{'type':'eq','fun':lambda x: x.sum()-(15*q-1),'jac':lambda x:np.ones(15)}],bounds=bounds,method='SLSQP',options={'ftol':1e-15,'maxiter':1000})
    center=[round(10**6*t) for t in res.x]
    val=sum(prod(center[j] for j in s) for s in terms)
    grad=[sum(prod(center[t] for t in s if t!=i) for s in terms if i in s) for i in range(15)]
    best=max(grad[i] for i in range(15) if i!=j)
    dot=(q+1)*grad[0]+(14*q-2)*best+max(0,grad[j]-best)*(q-1)
    ratio=F(dot**k,k**k*val**(k-1)*(len(terms)*q**k-(k*len(terms)//15)*q**(k-1)))
    print(k,q,j,float(ratio),flush=True)
    return ratio<=1,center

if __name__=="__main__":
    records=[]
    for k,qs in [(4,[1]),(5,[1,2]),(6,[1,2,3])]:
        props=tangency(k)
        for q in qs:
            good,c=economic(k,q,-1,*props)
            if good: records.append([k,q,-1,c])
            else:
                for j in range(1,15):
                    ok,c=two(k,q,j,props[0])
                    assert ok
                    records.append([k,q,j,c])
    Path(__file__).with_name('points.json').write_text(json.dumps(records,separators=(',',':'))+'\n',encoding='utf8')

"""Integer certificates for non-Petersen ten-vertex cubic kernels at length 15q±1."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sys

import networkx as nx

HERE=Path(__file__).resolve().parent
DENSITY=HERE.parent/'dec11-petersen-density'
sys.path.insert(0,str(DENSITY))
from certify import TARGET, independence, mincut


def tangent(family,a):
    val=0
    grad=[0]*15
    for monomial in family:
        w=prod(a[i] for i in monomial)
        val+=w
        for i in monomial:
            grad[i]+=w//a[i]
    return val,grad


def cut_bound(grad,lo,hi,m):
    remaining=m-sum(lo)
    value=sum(x*y for x,y in zip(lo,grad))
    for i in sorted(range(15),key=lambda i:-grad[i]):
        amount=min(remaining,hi[i]-lo[i])
        value+=amount*grad[i]
        remaining-=amount
    assert remaining==0
    return value


def certify_leaf(family,k,a,m,lo,hi,target):
    assert len(a)==15 and all(type(v) is int and v>0 for v in a)
    f,g=tangent(family,a)
    gmax=cut_bound(g,lo,hi,m)
    return gmax**k < (target+1)*k**k*f**(k-1)


def reduce_box(lo,hi,m):
    if sum(lo)>m or sum(hi)<m:
        return None
    # Each tighten is already implied by the sum and the other coordinates.
    lower=sum(lo)
    upper=sum(hi)
    return ([max(a,m-upper+b) for a,b in zip(lo,hi)],
            [min(b,m-lower+a) for a,b in zip(lo,hi)])


def split_box(lo,hi,i,v):
    l2=lo.copy()
    h1=hi.copy()
    assert 0<=i<15 and lo[i]<=v<hi[i]
    h1[i],l2[i]=v,v+1
    return [(lo,h1),(l2,hi)]


def verify_tree(tree,family,k,m,lo,hi,target,exception=None):
    box=reduce_box(lo,hi,m)
    if box is None:
        assert tree=='empty'
        return 1
    lo,hi=box
    if tree=='point':
        assert lo==hi
        value=sum(prod(lo[i] for i in b) for b in family)
        assert value<=target or (exception is not None and exception(lo,value))
        return 1
    if len(tree)==15:
        assert certify_leaf(family,k,tree,m,lo,hi,target)
        return 1
    i,v,*children=tree
    assert len(children)==2
    return sum(verify_tree(t,family,k,m,a,b,target,exception) for t,(a,b) in
               zip(children,split_box(lo,hi,i,v)))


def find_tree(family,k,m,lo,hi,target,data,exception=None):
    import numpy as np
    from scipy.optimize import minimize
    box=reduce_box(lo,hi,m)
    if box is None: return 'empty'
    lo,hi=box
    if lo==hi:
        value=sum(prod(lo[i] for i in b) for b in family)
        assert value<=target or (exception is not None and exception(lo,value)), (k,m,lo,target)
        return 'point'
    def obj(x):
        u=np.maximum(x,1e-10)
        mass=np.prod(u[data],axis=1)
        val=mass.sum()
        grad=np.bincount(data.ravel(),weights=np.repeat(mass,k),minlength=15)/u
        return -val/target,-grad/target
    initial=np.array(lo)+(m-sum(lo))/(sum(hi)-sum(lo))*(np.array(hi)-lo)
    opt=minimize(obj,initial,method='SLSQP',jac=True,bounds=list(zip(lo,hi)),
                 constraints=[{'type':'eq','fun':lambda x:sum(x)-m,'jac':lambda x:np.ones(15)}],
                 options={'ftol':1e-12,'maxiter':80})
    x=np.clip(opt.x,lo,hi)
    a=[max(1,int(round(z*10000000))) for z in x]
    if certify_leaf(family,k,a,m,lo,hi,target):
        return a
    # Split a nonintegral optimizer. The proof tree checks both boxes irrespective
    # of how the optimizer or this heuristic behaves on any particular machine.
    i=max((i for i in range(15) if lo[i]<hi[i]),
          key=lambda i:(min(x[i]-int(x[i]),int(x[i])+1-x[i]),hi[i]-lo[i]))
    v=min(hi[i]-1,max(lo[i],int(x[i])))
    return [i,v,*[find_tree(family,k,m,l,h,target,data,exception) for l,h in split_box(lo,hi,i,v)]]


def first_q(k,sign,U):
    for q in range(1,10000):
        goal=TARGET[k]*q**(k-1)*(q+sign*Q(k,15))
        if U*(q+sign*Q(1,15))**k<=goal:return q
    raise AssertionError("positive continuous gap not certified")


def inverse(A):
    n=len(A)
    mid=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if mid[j][i])
        mid[i],mid[j]=mid[j],mid[i]
        mid[i]=[x/mid[i][i] for x in mid[i]]
        for j in range(n):
            if j!=i:
                c=mid[j][i]
                mid[j]=[x-c*y for x,y in zip(mid[j],mid[i])]
    return [row[n:] for row in mid]


def star_inverse(g):
    edges=sorted(g.edges())
    H=[[0 if i==j else 13-len(set(a)&set(b)) for j,b in enumerate(edges)] for i,a in enumerate(edges)]
    d=178
    assert all(sum(row)==d for row in H)
    A=inverse(H)
    assert all(sum(row)==Q(1,d) for row in A)
    upper=max(Q(1,d)+(d-15)*max(row) for row in A)
    assert upper<2
    return upper


def main(make):
    points=json.loads((HERE/'improved.json').read_text())
    path=HERE/'finite.json'
    record={} if make else json.loads(path.read_text(encoding="utf8"))
    alljobs=set()
    bounds=[]
    leaves=0
    cases=0
    capq=0
    for g in nx.read_graph6(DENSITY/'cubic10.g6'):
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        if mincut(g)<3 or nx.is_isomorphic(g,nx.petersen_graph()):continue
        bounds.append(star_inverse(g))
        families=independence(g)
        for k in range(4,7):
            family=families[k]
            point=points[key][str(k)]
            assert len(point)==15 and all(type(a) is int and a>0 for a in point)
            val,grad=tangent(family,point)
            U=Q((15*max(grad))**k,k**k*val**(k-1))
            for sign in (-1,1):
                q0=first_q(k,sign,U)
                capq=max(capq,q0)
                for q in range(1,q0):
                    m=15*q+sign
                    goal=TARGET[k]*q**k+sign*(k*TARGET[k]//15)*q**(k-1)
                    assert k*TARGET[k]%15==0
                    tag=f'{key}/{k}/{q}/{sign}'
                    alljobs.add(tag)
                    if make:
                        import numpy as np
                        record[tag]=find_tree(family,k,m,[0]*15,[m]*15,goal,np.array(family))
                    leaves+=verify_tree(record[tag],family,k,m,[0]*15,[m]*15,goal)
                    cases+=1
        print(key,"running finite cases",cases,"leaf boxes",leaves,flush=True)
    assert len(bounds)==13 and len(points)==13 and set(record)==alljobs
    if make:path.write_text(json.dumps(record,separators=(',',':'))+'\n',encoding='utf8')
    print("Degree-3 maximum inverse-coordinate cap",max(bounds))
    print("13 competitor kernels; degrees 4-6 certified for every q ≥",capq,
          "by homogeneous caps;",cases,"remaining cases;",leaves,"integer leaf boxes.")


if __name__=='__main__':main('--find' in sys.argv)

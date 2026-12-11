"""Rational constrained supporting points for Petersen length vectors of mass 15q ± 1."""
from functools import reduce
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import comb,lcm,prod
from pathlib import Path
import json
import sys
from petersen import P,connected_after,inverse

def add(a,b,scale=1):
    return [(a[i] if i<len(a) else 0)+scale*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def power(a,k):
    return reduce(mul,[a]*k,[1])
def at(a,x):
    return sum(c*x**i for i,c in enumerate(a))
def shift(a,x):
    return [sum(a[j]*comb(j,i)*x**(j-i) for j in range(i,len(a))) for i in range(len(a))]

def tangency(k):
    terms=[s for s in combinations(range(15),k) if connected_after(s)]
    H=[[sum(i in s and j in s for s in terms) if i!=j else 0 for j in range(15)] for i in range(15)]
    # Fix the first coordinate and sum. Equalize all gradient coordinates 1,...,14.
    system=[[int(i==0) for i in range(15)], [1]*15]+[[H[j][i]-H[1][i] for i in range(15)] for j in range(2,15)]
    A=inverse(system)
    def solve(rhs): return [sum(x*y for x,y in zip(row,rhs)) for row in A]
    w=solve([-1,1]+[0]*13)
    second=[sum(sum(w[a]*w[b] for a,b in combinations([j for j in s if j!=i],2)) for s in terms if i in s) for i in range(15)]
    z=solve([0,0]+[second[1]-second[i] for i in range(2,15)])
    return terms,w,z

def tangent_polys(k,sigma,terms,w,z):
    den=lcm(*(t.denominator for t in w+z))
    point=[(int(den*b),int(den*sigma*a),den) for a,b in zip(w,z)]
    kinds=list(dict.fromkeys(point))
    names=[kinds.index(x) for x in point]
    def polynomial(sets):
        types=Counter(tuple(sorted(names[i] for i in s)) for s in sets)
        result=[0]
        for ts,count in types.items():
            result=add(result,reduce(mul,(kinds[j] for j in ts),[1]),count)
        return result
    value=polynomial(terms)
    grad=[polynomial([tuple(j for j in s if j!=i) for s in terms if i in s]) for i in range(15)]
    B=len(terms); homogeneous=[0]*(k-1)+[sigma*(k*B//15),B]
    rhs=mul([k**k],mul(homogeneous,power(value,k-1)))
    gaps=[]
    for gi in {tuple(g) for g in grad[1:]}:
        linear=add(mul([-sigma,1],grad[0]),mul([2*sigma,14],gi))
        gaps.append(add(rhs,power(linear,k),-1))
    return point,gaps

def check_small(terms,k,q,j,center):
    assert len(center)==15 and min(center)>=0
    value=sum(prod(center[a] for a in s) for s in terms)
    assert value>0
    grad=[sum(prod(center[a] for a in s if a!=i) for s in terms if i in s) for i in range(15)]
    if j==-1:
        dot=(q+1)*grad[0]+(14*q-2)*max(grad[1:])
    else:
        assert 1<=j<15
        best=max(grad[i] for i in range(15) if i!=j)
        dot=(q+1)*grad[0]+(14*q-2)*best+(q-1)*max(0,grad[j]-best)
    right=k**k*value**(k-1)*(len(terms)*q**k-(k*len(terms)//15)*q**(k-1))
    assert dot**k<=right

def audit(write_points=False):
    records=json.loads(Path(__file__).with_name('points.json').read_text(encoding='utf8'))
    used=set()
    symbolic=[]
    for k in range(2,7):
        terms,w,z=tangency(k)
        for sign in (-1,1):
            pt,gaps=tangent_polys(k,sign,terms,w,z)
            for Q in range(1,201):
                if (all(min(shift(v,Q))>=0 for v in pt)
                    and all(at(v,Q)>0 for v in pt[1:])
                    and all(min(shift(g,Q))>=0 for g in gaps)):
                    break
            else: raise ValueError((k,sign))
            symbolic.append([k,sign,Q,pt])
            for q in range(1,Q):
                assert sign==-1
                witnesses={j:pt0 for d,t,j,pt0 in records if d==k and t==q}
                assert set(witnesses) in ({-1},set(range(1,15)))
                for j,c in witnesses.items():
                    check_small(terms,k,q,j,c)
                    used.add((k,q,j))
            print(k,sign,"symbolic certificate for q >=",Q,"all smaller q passed",flush=True)
    assert used=={(d,t,j) for d,t,j,_ in records} and len(used)==len(records)
    if write_points:
        Path(__file__).with_name("polynomials.json").write_text(json.dumps(symbolic,separators=(",",":"))+"\n",encoding="utf8")

if __name__=="__main__": audit("--write-points" in sys.argv)

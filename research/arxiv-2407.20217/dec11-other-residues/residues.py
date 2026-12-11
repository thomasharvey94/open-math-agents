"""Check all-length-residue competitors against explicit balanced Petersen templates."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,prod
from pathlib import Path
import json
import sys

import networkx as nx

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'dec11-petersen-other'))
import certificate as c


def coefficients(family,subset,k):
    return [sum(comb(len(set(m)&subset),i) for m in family) for i in range(k+1)]


def first(bern,U,k,r):
    # The coefficients of P(q)-U(q+r/15)^k in descending degree.
    d=[a-U*comb(k,i)*Q(r,15)**i for i,a in enumerate(bern)]
    # Every power coefficient after translating q to q0+z is positive.
    for q in range(1,51):
        if all(sum(x*comb(k-i,j)*q**(k-i-j) for i,x in enumerate(d) if k-i>=j)>0
               for j in range(k+1)):
            return q
    raise AssertionError("large-size tangent failed")


def templates():
    g=nx.petersen_graph()
    edges=sorted(tuple(sorted(e)) for e in g.edges())
    families=c.independence(g)
    assert tuple(map(len,families))==c.TARGET
    values={}
    for key,chosen in json.loads((HERE/'templates.json').read_text()).items():
        r=int(key);S=set(chosen)
        assert len(S)==len(chosen)==r and all(0<=i<15 for i in S)
        degrees=[sum(i in S for i,e in enumerate(edges) if v in e) for v in g]
        assert max(degrees)-min(degrees)<=1
        w=[int(i in S)-Q(r,15) for i in range(15)]
        remainder=sum(v**3 for v in w)/3 - sum(prod(w[i] for i,e in enumerate(edges) if v in e)
                                                for v in g)
        assert remainder>=-Q(1,2)
        assert sum(v*v for v in w)==Q(r*(15-r),15)
        assert sum((v-Q(r,5))**2 for v in degrees)<=Q(5,2)
        values[r]={k:coefficients(families[k],S,k) for k in range(4,7)}
    assert set(values)==set(range(2,14))
    return values


def main():
    values=templates()
    points=json.loads((c.HERE/'improved.json').read_text())
    caps={r:[0,0,0] for r in values}
    count=0
    for g in nx.read_graph6(c.DENSITY/'cubic10.g6'):
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        if c.mincut(g)<3 or nx.is_isomorphic(g,nx.petersen_graph()):continue
        count+=1
        family=c.independence(g)
        for k in range(4,7):
            a=points[key][str(k)]
            assert len(a)==15 and all(type(i) is int and i>0 for i in a)
            v,grad=c.tangent(family[k],a)
            U=Q((15*max(grad))**k,k**k*v**(k-1))
            for r in values:
                caps[r][k-4]=max(caps[r][k-4],first(values[r][k],U,k,r))
    assert count==len(points)==13
    for r,limits in caps.items():
        print("residue",r,"strict uniform sufficient q by degree 4,5,6:",*limits)
    print("All large-size comparisons hold from q =",max(max(v) for v in caps.values()))


if __name__=='__main__': main()

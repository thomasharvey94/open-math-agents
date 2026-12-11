"""Standalone exact audit from cut masks, point evaluations, and finite differences."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
here=Path(__file__).parent

def connected_deletions():
    edges=[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)]
    cuts={sum(1<<j for j,(u,v) in enumerate(edges) if ((s>>u)^(s>>v))&1)
          for s in range(1,1023,2)}
    small=sorted((x for x in cuts if x.bit_count()<=6),key=int.bit_count)
    bonds=[]
    for x in small:
        if not any(x&b==b for b in bonds): bonds.append(x)
    out=[]
    for k in range(7):
        terms=[]
        for s in combinations(range(15),k):
            mask=sum(1<<j for j in s)
            if not any(mask&b==b for b in bonds): terms.append(s)
        out.append(terms)
    assert list(map(len,out))==[1,15,105,445,1230,2172,2000]
    return out

def raw(terms,point):
    assert min(point)>=0
    v=0
    g=[0]*15
    for s in terms:
        x=prod(point[i] for i in s)
        v+=x
        for i in s:
            g[i]+=x//point[i] if point[i] else prod(point[j] for j in s if j!=i)
    assert v>0
    return v,g

def differences_positive(seq,strict=False):
    assert (seq[0]>0 if strict else seq[0]>=0)
    while len(seq)>1:
        seq=[b-a for a,b in zip(seq,seq[1:])]
        assert seq[0]>=0

def rhs(q,sign,k,terms,v):
    incident=sum(0 in s for s in terms)
    assert all(sum(i in s for s in terms)==incident for i in range(1,15))
    return k**k*v**(k-1)*(len(terms)*q**k+sign*incident*q**(k-1))

def main():
    sets=connected_deletions()
    symbolic=json.loads((here/'polynomials.json').read_text())
    finite=json.loads((here/'points.json').read_text())
    expected={(k,s) for k in range(2,7) for s in (-1,1)}
    assert len(symbolic)==len(expected) and {(k,s) for k,s,*_ in symbolic}==expected
    covered=set()
    for k,sign,Q,polys in symbolic:
        assert 1<=Q and len(polys)==15 and all(len(a)==3 for a in polys)
        terms=sets[k]
        for a in polys:
            differences_positive([sum(z*q**i for i,z in enumerate(a)) for q in range(Q,Q+3)])
        vals=[[] for _ in range(14)]
        degree=2*k*k-k
        for q in range(Q,Q+degree+1):
            point=[sum(z*q**i for i,z in enumerate(a)) for a in polys]
            v,g=raw(terms,point)
            b=rhs(q,sign,k,terms,v)
            for j in range(1,15):
                dot=(q-sign)*g[0]+(14*q+2*sign)*g[j]
                vals[j-1].append(b-dot**k)
        for ys in vals: differences_positive(ys)
        # All nonzero-coordinate point polynomials stay positive.
        for a in polys[1:]:
            differences_positive([sum(z*q**i for i,z in enumerate(a)) for q in range(Q,Q+3)],True)
        assert any(0 not in s for s in terms)
        for q in range(1,Q):
            assert sign==-1
            local={j:pt for h,t,j,pt in finite if (h,t)==(k,q)}
            assert set(local) in ({-1},set(range(1,15)))
            for j,point in local.items():
                assert len(point)==15
                v,g=raw(terms,point)
                if j==-1: dot=(q+1)*g[0]+(14*q-2)*max(g[1:])
                else:
                    # Enumerate the possible LP vertices after assigning the necessary
                    # q+1 to coordinate zero and bounding coordinate j above by q-1.
                    dot=(q+1)*g[0]+max((14*q-2-t)*g[i]+t*g[j]
                        for t in (0,q-1) for i in range(15) if i!=j)
                assert dot**k<=rhs(q,sign,k,terms,v)
                covered.add((k,q,j))
    assert len(covered)==len(finite)
    print("10 unbounded degree certificates and",len(finite),"small supporting points verified")

if __name__=="__main__": main()

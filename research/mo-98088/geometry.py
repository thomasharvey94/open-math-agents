"""Rooted cuts and integer cost certificates for a labelled tree."""
from fractions import Fraction
from math import isqrt


def branches(tree,n):
    neighbors=[[] for _ in range(2*n-2)]
    for i,j in tree:
        neighbors[i].append(j)
        neighbors[j].append(i)
    cuts=[]
    def visit(node,parent):
        subset=(1<<node) if node<n else 0
        for child in neighbors[node]:
            if child!=parent:
                child_set=visit(child,node)
                cuts.append((node,child,child_set))
                subset|=child_set
        return subset
    visit(n-1,-1)
    return cuts


def bounds(terminals,candidate):
    """Exact cut checks for a given topology which can have internal labelled terminals."""
    n=len(terminals)
    tree=candidate["tree"]
    pts=[t["location"] for t in terminals]; d=len(pts[0])
    w=[t["population"] for t in terminals]; W=sum(w)
    pos=[[v*10**6 for v in p] for p in pts]+candidate["internal_micrometres"]
    zs=candidate["loads"]["numerators"]; den=candidate["loads"]["denominator"]
    if not (len(zs)==n and all(len(z)==d and all(type(v) is int for v in z) for z in zs)
            and all(sum(col)==0 for col in zip(*zs)) and type(den) is int and den>0):
        raise ValueError("unbalanced or malformed dual")
    if len(pos)!=max(max(e) for e in tree)+1 or any(len(p)!=d or any(type(x) is not int for x in p) for p in pos):
        raise ValueError("invalid layout")
    lower=Fraction(sum(a*b for p,z in zip(pts,zs) for a,b in zip(p,z)),den)
    upper=Fraction()
    for i,j,s in branches(tree,n):
        ids=[h for h in range(n) if s>>h&1]
        mass=sum(w[h] for h in ids)
        sq=mass*(W-mass)
        flux=sum(sum(zs[h][k] for h in ids)**2 for k in range(d))
        if W*W*flux>den*den*sq: raise ValueError("cut capacity exceeded")
        rad=sq*sum((p-q)**2 for p,q in zip(pos[i],pos[j]))
        u=isqrt(rad)
        upper+=Fraction(u+int(u*u!=rad),W*10**6)
    if lower>upper: raise ValueError("inconsistent bounds")
    return lower,upper



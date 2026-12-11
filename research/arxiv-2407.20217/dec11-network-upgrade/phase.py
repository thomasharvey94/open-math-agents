"""Isolate every change of the exceptional-link upper envelope using exact real roots."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json

import sympy as sp
from upgrade import upper_hull

x=sp.symbols("x")  # ordinary-link survival odds


def polynomials(rows):
    return [(sum(v*x**k for k,v in enumerate(r["absent"][4:])),
             sum(v*x**k for k,v in enumerate(r["present"][4:]))) for r in rows]


def changes(curves):
    factors=set()
    def add(expr):
        for factor,_ in sp.factor_list(expr,x)[1]:
            if factor!=x:
                factors.add(factor)
    for (a,b),(c,d) in combinations(curves,2):
        add(a-c)
        add(b-d)
    for (a,b),(c,d),(e,f) in combinations(curves,3):
        add((a-e)*(d-f)-(c-e)*(b-f))
    roots=[]
    for f in factors:
        for (lo,hi),_ in sp.polys.polytools.intervals(f,eps=sp.Rational(1,10**14),inf=0):
            if hi>0:
                roots.append((F(lo),F(hi),f))
    roots.sort(key=lambda r:r[:2])
    assert all(b<c for (_,b,_),(c,_,_) in zip(roots,roots[1:]))
    return roots


def winners(curves,odds):
    ab=[(F(a.subs(x,odds)),F(b.subs(x,odds))) for a,b in curves]
    lines={}
    for i,(a,b) in enumerate(ab,1):
        slope=b-a
        if slope not in lines or a>lines[slope][0]:
            lines[slope]=(a,i,None)
    return tuple(i for _,_,_,_,i,_ in upper_hull(lines))


if __name__=="__main__":
    rows=json.loads(Path(__file__).with_name("profiles.json").read_text())
    curves=polynomials(rows)
    roots=changes(curves)
    previous=None
    for i in range(len(roots)+1):
        left=roots[i-1][1] if i else F(0)
        right=roots[i][0] if i<len(roots) else left+2
        ordering=winners(curves,(left+right)/2)
        if ordering!=previous:
            p=left/(1+left)
            print("p above",f"{float(p):.12f}","critical odds polynomial",
                  roots[i-1][2] if i else "x","winners for increasing q",ordering)
        previous=ordering
    print("verified",len(roots)+1,"open intervals before merging repeated orderings")

"""Exact mask-adaptive estimator upper bound. Standard Python only."""
from fractions import Fraction as F
from pathlib import Path
import json

N, Q, H = 100, 990, 10**8
W = [495 + 4*i for i in range(N)]

def read_estimator(path):
    data = json.loads(Path(path).read_text(encoding="utf8"))
    coeff, table, scale = data["a"], data["B"], data["scale"]
    deg = len(coeff)-1
    assert len(table)==deg+1 and all(len(row)==deg+1 for row in table)
    basis = []
    for i in range(N):
        y = 2*i-(N-1)
        t = [1,y]
        for k in range(2,deg+1):
            t.append(2*y*t[-1]-(N-1)**2*t[-2])
        basis.append([v*(N-1)**(deg-k) for k,v in enumerate(t)])
    D = (N-1)**deg
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    avec = [round(F(H*dot(row,coeff), scale*D)) for row in basis]
    columns = list(zip(*table))
    left = [[dot(row,col) for col in columns] for row in basis]
    bmat = [[0 if i==j else round(F(H*dot(left[i],row), scale*D*D))
             for j,row in enumerate(basis)] for i in range(N)]
    return avec,bmat

def upper(a,b,missing=W):
    n=len(missing)
    observed=[Q-w for w in missing]
    var=[w*o for w,o in zip(missing,observed)]
    # m numerators use denominator H*Q; the same is true for U.
    m = [w*H-o*ai for w,o,ai in zip(missing,observed,a)]
    U = [[Q*(H+a[i]) if i==j else -observed[i]*b[i][j] for j in range(n)] for i in range(n)]
    weighted = [[u*v for u,v in zip(row,var)] for row in U]
    l1=0
    for i in range(n):
        for j in range(i+1):
            k = Q**2*m[i]*m[j]+sum(t*y for t,y in zip(weighted[i],U[j]))
            if i==j:
                k += var[i]*sum(v*bik*bik for v,bik in zip(var,b[i]))
            else:
                k += var[i]*var[j]*b[i][j]*b[j][i]
            l1 += abs(k) * (1 if i==j else 2)
    return F(l1, Q**4*H**2)

if __name__=="__main__":
    cert = upper(*read_estimator(Path(__file__).with_name("estimator.json")))
    print("Independent-mask upper:", cert)
    assert cert < F(211965,1000)
    print("Upper < 211.965")

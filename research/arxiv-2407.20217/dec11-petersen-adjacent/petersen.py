"""Petersen connectivity and exact rational linear algebra."""
from fractions import Fraction as F

P=tuple((i,(i+1)%5) for i in range(5))+tuple((5+i,5+(i+2)%5) for i in range(5))+tuple((i,5+i) for i in range(5))


def connected_after(failed):
    seen={0}
    for _ in range(9):
        for j,(u,v) in enumerate(P):
            if j not in failed and (u in seen or v in seen): seen.update((u,v))
    return len(seen)==10


def inverse(a):
    n=len(a)
    rows=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        i=next(i for i in range(j,n) if rows[i][j])
        rows[j],rows[i]=rows[i],rows[j]
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i!=j:
                scale=rows[i][j]
                rows[i]=[x-scale*y for x,y in zip(rows[i],rows[j])]
    return [r[n:] for r in rows]

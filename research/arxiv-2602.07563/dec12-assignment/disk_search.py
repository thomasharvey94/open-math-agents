"""Reproducible finite part of the assignment zero-free check. No external libraries."""
from hashlib import sha256
from math import gcd
import argparse
import json
from pathlib import Path
from time import perf_counter


def poly_add(x,y):
    if len(x)<len(y):
        x,y=y,x
    z=x.copy()
    for i,v in enumerate(y):
        z[i]+=v
    return z


def mul(x,y):
    if len(y)<len(x):
        x,y=y,x
    if len(x)==1:
        return [x[0]*t for t in y]
    z=[0]*(len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            z[i+j]+=u*v
    return z


def num(k,m,n):
    """L[k,k] times the product of all k(k+1)/2 linear denominators."""
    prev=[[1]]
    col=[[1] for _ in range(k)]
    for i in range(1,k+1):
        d=n-k+i
        row=[[1]]
        out=[]
        for j in range(i):
            a=m-j
            # Earlier cells in this row and this column are the missing factors.
            x=[d*t for t in mul(prev[j],row[-1])]
            if j:
                y=poly_add([0]+[(i-j+1)*t for t in out[-1]],
                           [d*t for t in mul(prev[j-1],row[-1])])
                x=poly_add(x,[a*t for t in mul(y,col[j])])
            out.append(x)
            factor=[a*d,j-i]
            row.append(mul(row[-1],factor))
            col[j]=mul(col[j],factor)
        if any(t%d for t in out[-1]):
            raise ArithmeticError("Non-integral diagonal")
        x=poly_add(mul(prev[-1],row[-1]),[0]+[t//d for t in out[-1]])
        while len(x)>1 and x[-1]==0:
            x.pop()
        out.append(x)
        prev=out
    return prev[-1]


def ladder(coeff,bits):
    """Schur reduction with outward integer bounds and exact common rescalings."""
    # [lo,hi] is scaled by the same positive power of two for the whole row.
    lo=hi=coeff
    while len(lo)>1:
        shift=max(0,max(x.bit_length() for x in lo+hi)-bits)
        if shift:
            lo=[x>>shift for x in lo]
            hi=[-((-x)>>shift) for x in hi]
        a,b,c,d=lo[0],hi[0],lo[-1],hi[-1]
        if a<=max(-c,d):
            return False
        lower,upper=[],[]
        for j in range(len(lo)-1):
            x,y,u,v=lo[j],hi[j],lo[-1-j],hi[-1-j]
            p,q,r,s=c*u,c*v,d*u,d*v
            lower.append((a if x>=0 else b)*x-max(p,q,r,s))
            upper.append((b if y>=0 else a)*y-min(p,q,r,s))
        lo,hi=lower,upper
    return lo[0]>0


def certify(k,m,n):
    p=num(k,m,n)
    if not p[0]>0 or len(p)!=1+k*(k-1)//2:
        raise ArithmeticError(("degree or sign",k,m,n))
    g=gcd(m*n,k)
    scaled=[x*(m*n//g)**j*(k//g)**(len(p)-1-j) for j,x in enumerate(p)]
    for bits in [96,192,384,768,1536]:
        if ladder(scaled,bits):
            return bits,p
    raise ArithmeticError(("unresolved",k,m,n))


def batch(k,start,stop):
    h=sha256()
    counts={}
    for m in range(start,stop):
        for n in range(k,m+1):
            bits,p=certify(k,m,n)
            h.update((str([k,m,n,p])+"\n").encode("ascii"))
            counts[bits]=counts.get(bits,0)+1
    return dict(k=k,first_m=start,stop_m_exclusive=stop,cases=sum(counts.values()),
                precision=counts,sha256=h.hexdigest())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("--start",type=int)
    parser.add_argument("--stop",type=int)
    parser.add_argument("--save",type=Path)
    args=parser.parse_args()
    start=args.start or args.k
    stop=args.stop or 4*args.k**2
    if not 1<=args.k<=start<stop:
        parser.error("Expected 1 <= k <= start < stop")
    t=perf_counter()
    result=batch(args.k,start,stop)
    text=json.dumps(result,sort_keys=True,indent=2)
    print(text,round(perf_counter()-t,2),flush=True)
    if args.save:
        args.save.write_text(text+"\n",encoding="ascii")

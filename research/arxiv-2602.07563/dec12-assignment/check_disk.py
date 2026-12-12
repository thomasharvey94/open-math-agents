"""Cross-check the recursion, transformations and coverage of replay reports."""
import argparse
from fractions import Fraction as Q
import json
from math import gcd,prod
from pathlib import Path
from subprocess import check_output
from check_cost import direct
from disk_search import num
from wide_tail import cutoff,envelope

here=Path(__file__).resolve().parent

def check(ok):
    if not ok:
        raise ArithmeticError("Comparison failed")

def value(p,x):
    y=0
    for c in reversed(p):
        y=y*x+c
    return y

def compare(cpp):
    cases=[(k,m,n) for k in range(2,13) for m,n in
           [(k,k),(k+5,k),(k+7,k+4),(4*k*k+3,3*k+2)]]
    cases.extend([(16,16,16),(18,231,38),(21,21,21),(22,448,257),(25,560,49)])
    if cpp:
        lines=check_output([here/"build"/"cross_disk"],
            input="".join(f"{k} {m} {n}\n" for k,m,n in cases),text=True).splitlines()
        check(len(lines)==2*len(cases))
    count=0
    for a,(k,m,n) in enumerate(cases):
        p=num(k,m,n)
        d=len(p)-1
        check(d==k*(k-1)//2)
        q=[c*(-1)**j for j,c in enumerate(p)]
        # The first instances are complete interpolation tests. Sample the bigger ones.
        samples=range(k*(k+1)//2+1) if k<=12 else [0,1,23,317]
        for t in samples:
            s=Q(t,3)
            D=prod((m-j)*(n-k+i)+(i-j)*s for i in range(1,k+1) for j in range(i))
            check(direct(k,m,n,s)*D==value(q,s))
            count+=1
        if cpp:
            check(q==list(map(int,lines[2*a].split())))
            h=list(map(int,lines[2*a+1].split()))[::-1]
            check(len(h)==d+1)
            g=gcd(m*n,k)
            for x in range(d+1):
                expected=((k//g)*(x+1))**d*value(q,Q(m*n*(x-1),k*(x+1)))
                check(value(h,x)==expected)
    print("Checked",len(cases),"polynomials and",count,"direct recurrence values. C++ comparison:",cpp)

def inventory(last):
    totals=[0,0]
    print(" k  cutoff  pairs  Routh bits  Schur bits")
    for k in range(2,last+1):
        m=cutoff(k)
        e=envelope(k,m)
        check(e<1 and (m==k+1 or envelope(k,m-1)>=1))
        count=(m-k)*(m-k+1)//2
        bits=[]
        for i,kind in enumerate(("routh","certified")):
            path=here/f"{kind}-{k}.json"
            if i==1 and k>16 and not path.exists():
                bits.append("-")
                continue
            data=json.loads(path.read_text())
            check((k,k,m,count,str(e))==tuple(data[f] for f in
                  ("k","first_m","stop_m_exclusive","cases","envelope")))
            check(data["max_bits"]>0)
            bits.append(data["max_bits"])
            totals[i]+=count
        print(f"{k:2} {m:6} {count:7} {bits[0]:10} {bits[1]:11}")
    print("Total cases",totals)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpp",action="store_true")
    parser.add_argument("--last",type=int,default=16)
    args=parser.parse_args()
    compare(args.cpp)
    inventory(args.last)

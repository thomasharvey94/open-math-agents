"""Exact optimal reliability for arbitrary ordinary p and exceptional q, including parallels."""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json
import numpy as np

from upgrade import N, PAIRS, partitions, supports, compositions, direct, upper_hull


def signatures():
    parts=list(partitions())
    crossing=np.array([[int(pi[u]!=pi[v]) for u,v in PAIRS] for pi in parts],dtype=np.int64)
    mu=np.array([(-1)**max(pi)*factorial(max(pi)) for pi in parts],dtype=np.int64)
    choose=np.array([[comb(10-i,k) for i in range(11)] for k in range(11)],dtype=np.int64)
    known={}
    count=0
    for support,orbit in supports():
        copies=np.array(list(compositions(len(support))),dtype=np.int64)
        count+=len(copies)*orbit
        cuts=copies@crossing[:,list(support)].T
        terms=choose[:,cuts]*mu
        absent=terms.sum(axis=2).T
        present=(terms@(1-crossing)).transpose(1,2,0)
        assert np.all(absent>=0) and np.all(present>=absent[:,None,:])
        for i,raw_row in enumerate(absent):
            row=tuple(int(v) for v in raw_row)
            for j,raw_forced in enumerate(present[i]):
                sig=row+tuple(int(v) for v in raw_forced)
                if sig not in known:
                    known[sig]=(tuple((PAIRS[e],int(n)) for e,n in zip(support,copies[i])),PAIRS[j])
    assert count==comb(24,10)
    return known


def nondominated(known):
    front=[]
    for candidate in sorted(known,key=lambda v:(sum(v),v),reverse=True):
        if not any(all(a>=b for a,b in zip(maximal,candidate)) for maximal in front):
            front.append(candidate)
    return front


def exact_hull(reps,p):
    a,b=p.numerator,p.denominator
    weights=[a**k*(b-a)**(10-k) for k in range(11)]
    lines={}
    for sig,rep in reps.items():
        absent=sum(c*w for c,w in zip(sig[:11],weights))
        present=sum(c*w for c,w in zip(sig[11:],weights))
        slope=present-absent
        if slope not in lines or absent>lines[slope][0]:
            lines[slope]=(absent,*rep)
    return upper_hull(lines)


if __name__=="__main__":
    known=signatures()
    front=nondominated(known)
    reps={s:known[s] for s in front}
    print(len(known),"distinct conditional signatures;",len(front),"undominated")
    result=[dict(absent=s[:11],present=s[11:],ordinary=known[s][0],special=known[s][1]) for s in front]
    output=Path(__file__).parent
    (output/"profiles.json").write_text(json.dumps(result,indent=2)+"\n")
    for p in [F(1,4),F(1,2),F(9,10),F(17,19)]:
        hull=exact_hull(reps,p)
        if p!=F(17,19):
            check=json.loads((output/"envelopes.json").read_text())[str(p)]
            assert [(str(l),str(u),a,d) for l,u,a,d,_,_ in hull]==[
                (r["lower"],r["upper"],r["constant"],r["slope"]) for r in check]
        for _,_,a,d,ordinary,e in hull:
            assert direct(ordinary,e,p)==(a,d)
        print(p,"has",len(hull),"active lines")

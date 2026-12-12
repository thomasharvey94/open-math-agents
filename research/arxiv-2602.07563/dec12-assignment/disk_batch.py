"""Exact all-dimensions assignment tests with outward-rounded integer intervals."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from math import gcd
from hashlib import sha256
from pathlib import Path
import json
from time import perf_counter
from disk_search import num, ladder
from wide_tail import cutoff, envelope


def check(k,m,n):
    p=num(k,m,n)
    if p[0]<=0 or len(p)!=k*(k-1)//2+1:
        raise ArithmeticError(("numerator",k,m,n))
    g=gcd(m*n,k)
    data=[x*(m*n//g)**j*(k//g)**(len(p)-1-j) for j,x in enumerate(p)]
    bits=max(96, 5*k*k)
    for _ in range(6):
        if ladder(data,bits):
            return bits,p
        bits*=2
    raise ArithmeticError(("undecided",k,m,n))


def piece(x):
    k,m=x
    h=sha256()
    bits=0
    for n in range(k,m+1):
        b,p=check(k,m,n)
        bits=max(bits,b)
        h.update((str([k,m,n,p])+"\n").encode("ascii"))
    return m,bits,h.digest()


def run(pool,k):
    st=perf_counter()
    bound=cutoff(k)
    limit=envelope(k,bound)
    h=sha256()
    maximum=0
    cases=0
    for i,(m,b,digest) in enumerate(pool.map(piece,[(k,m) for m in range(bound-1,k-1,-1)])):
        if m!=bound-1-i:
            raise ArithmeticError("Missing row")
        maximum=max(b,maximum)
        h.update(digest)
        cases+=m-k+1
    if cases!=(bound-k)*(bound-k+1)//2 or limit>=1:
        raise ArithmeticError("Incomplete domain")
    result=dict(k=k,first_m=k,stop_m_exclusive=bound,cases=cases,
                envelope=str(limit),max_bits=maximum,sha256=h.hexdigest())
    print(k,bound,cases,maximum,round(perf_counter()-st,2),flush=True)
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sizes",type=int,nargs="+")
    ap.add_argument("--workers",type=int,default=4)
    ap.add_argument("--verify",action="store_true")
    args=ap.parse_args()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for k in args.sizes:
            data=run(pool,k)
            path=Path(__file__).with_name(f"certified-{k}.json")
            if args.verify:
                if data!=json.loads(path.read_text()):
                    raise ArithmeticError(f"Report differs for k={k}")
            else:
                path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="ascii")

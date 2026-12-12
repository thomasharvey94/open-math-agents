"""Brute-force investment alternatives on small instances, including tampered reports."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
from random import Random
from upgrade import audit, combine, cost, minimize, read
from test_reserve import brute


def optimum(table,options,q,t):
    best=None
    for size in range(len(options)+1):
        for plan in combinations(options,size):
            v=cost(options,plan)
            if best is not None and v>=best:
                continue
            new=combine(table,options,plan)
            time=brute(new,q)
            if time is not None and time<=t:
                best=v
    return best


def compare(table,options,q,t):
    report=minimize(table,options,q,t)
    audit(table,options,q,t,report)
    ref=optimum(table,options,q,t)
    assert report["cost"]==ref,(table,options,q,t,report,ref)
    return report


def must_fail(args,data):
    try:
        audit(*args,data)
    except ValueError:
        return
    raise AssertionError("Damaged certificate accepted")


def main():
    base=Path(__file__).parent
    table,options=(read(base/n) for n in ("response-times.json","options.json"))
    args=(table,options,1,16)
    demo=read(base/"upgrade-certificate.json")
    audit(*args,demo)
    assert compare(*args)==demo
    for t,expected in zip(range(15,20),[None,11,7,4,0]):
        data=minimize(table,options,1,t)
        audit(table,options,1,t,data)
        assert data["cost"]==expected
    for i in range(7):
        bad=deepcopy(demo)
        row=bad["lower"]["rows"][0]
        if i==0: row["price"]+=1
        if i==1: row["pool"]=[]
        if i==2: row["price"]=None
        if i==3: bad["lower"]["rows"].pop()
        if i==4: bad["plan"].append(bad["plan"][0])
        if i==5: bad["witness"]["minutes"]=14
        if i==6: row["jobs"]=[]
        must_fail(args,bad)
    rng=Random(99555)
    branches=0
    impossible=0
    for i in range(1250):
        n=rng.randint(1,4)
        m=rng.randint(n,5)
        def row():
            return {str(w):rng.randrange(6) for w in range(m) if rng.random()<.5}
        table={str(j):row() for j in range(n)}
        options={str(a):{"cost":rng.randrange(7),"times":{j:row() for j in table}}
                 for a in range(rng.randint(0,6))}
        args=(table,options,rng.randrange(min(2,m-n)+1),rng.randrange(5))
        report=compare(*args)
        if report["plan"] is None:
            impossible+=1
        if "branches" in report["lower"]:
            branches+=1
            damaged=deepcopy(report)
            damaged["lower"]["branches"].popitem()
            must_fail(args,damaged)
    assert branches>0 and impossible>0
    print("1,250 random investment comparisons passed.",branches,"required branching.",
          impossible,"infeasible. Demo and tampering tests passed.")


if __name__=="__main__":
    main()

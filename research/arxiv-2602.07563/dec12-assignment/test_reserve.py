"""Independent exhaustive test against a set-based dynamic program."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
from random import Random
from reserve import solve,verify,read,dispatch


def brute(table,q):
    names=sorted({w for row in table.values() for w in row})
    result=0
    for absent in combinations(names,min(len(names),q)):
        costs={frozenset():0}
        for row in table.values():
            nxt={}
            for used,t in costs.items():
                for w,t2 in row.items():
                    if w not in used and w not in absent:
                        s=used|{w}
                        nxt[s]=min(nxt.get(s,float("inf")),max(t,t2))
            costs=nxt
        if not costs:
            return None
        result=max(result,min(costs.values()))
    return result


def check(table,q):
    data=solve(table,q)
    verify(table,q,data)
    expected=brute(table,q)
    assert data["minutes"]==expected,(table,q,expected,data)
    if expected is None:
        return
    names={w for row in table.values() for w in row}
    for lost in combinations(names,q):
        f=dispatch(table,q,expected,lost)
        assert len(set(f.values()))==len(table)==len(f)
        assert not set(lost)&set(f.values())
        assert all(table[j][f[j]]<=expected for j in table)


if __name__=="__main__":
    d=Path(__file__).parent
    table=read(d/"response-times.json")
    data=read(d/"reserve-certificate.json")
    verify(table,1,data)
    for i in range(5):
        bad=deepcopy(data)
        task="Pump inspection"
        if i==0: bad["tests"].pop(task)
        if i==1: bad["tests"][task]["duplicates"]=["Alex"]
        if i==2: bad["obstruction"]["absent"]=[]
        if i==3: bad["obstruction"]["jobs"]*=2
        if i==4: bad["minutes"]=18
        try:
            verify(table,1,bad)
        except ValueError:
            pass
        else:
            raise AssertionError("Defective certificate accepted")
    for q in range(4):
        check(table,q)
    for mask in range(1<<12):
        table={str(j):{str(w):1 for w in range(4) if mask&(1<<(4*j+w))} for j in range(3)}
        for q in range(3):
            check(table,q)
    rng=Random(611065)
    for _ in range(500):
        n=rng.randrange(1,8)
        table={str(j):{str(w):rng.randrange(40) for w in range(n) if rng.random()<.8}
            for j in range(rng.randrange(1,6))}
        check(table,rng.randrange(4))
    print("12,288 exhaustive cases, 500 timed cases, demo, dispatch and certificate tests passed.")

"""Smallest worst-case response time after any q absences, with certificates."""
from collections import deque
import argparse
import json
from pathlib import Path
import sys


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    record=dict(pairs)
    require(len(pairs)==len(record),"Duplicate JSON key")
    return record


def read(path):
    return json.loads(path.read_text(encoding="utf-8"),object_pairs_hook=unique)


def valid(table,q):
    require(type(table) is dict and table and all(type(j) is str and j.strip() for j in table),
            "Supply a nonempty object of named tasks")
    require(type(q) is int and q>=0,"Need a nonnegative whole number of absences")
    for row in table.values():
        require(type(row) is dict and all(type(w) is str and w.strip() and
            type(t) is int and t>=0 for w,t in row.items()),
            "Use a named resource and a nonnegative integer time for each eligible pair")


def eligible(table,t):
    return {job: sorted(w for w,mins in row.items() if mins<=t)
            for job,row in table.items()}


def match(edges,labels):
    """Augment from a new slot. If blocked, return the reachable left set."""
    left,right={},{}
    for root in range(len(labels)):
        reached={root}
        parent={}
        queue=deque([root])
        last=None
        while queue and last is None:
            u=queue.popleft()
            for w in edges[labels[u]]:
                if w in parent:
                    continue
                parent[w]=u
                if w not in right:
                    last=w
                    break
                if right[w] not in reached:
                    queue.append(right[w])
                    reached.add(right[w])
        if last is None:
            return None,sorted({labels[u] for u in reached})
        while last is not None:
            u=parent[last]
            old=left.get(u)
            left[u]=last
            right[last]=u
            last=old
    return [left[i] for i in range(len(labels))],None


def obstruction(edges,jobs,q):
    pool=sorted(set().union(*(edges[j] for j in jobs)))
    remove=max(0,len(pool)-len(jobs)+1)
    require(remove<=q,"Internal error in deficient set")
    return {"jobs":jobs,"eligible":pool,"absent":pool[:remove]}


def check_time(table,q,t):
    edges=eligible(table,t)
    cert={}
    for j in edges:
        if len(edges[j])<=q:
            return None,obstruction(edges,[j],q)
    for j in edges:
        placement,failed=match(edges,list(edges)+[j]*q)
        if failed:
            return None,obstruction(edges,failed,q)
        cert[j]={"base":dict(zip(edges,placement)),"duplicates":sorted(placement[len(edges):])}
        if not q:
            break
    return cert,None


def solve(table,q):
    valid(table,q)
    possible=sorted({t for row in table.values() for t in row.values()})
    lo,hi=-1,len(possible)
    while hi-lo>1:
        mid=(lo+hi)//2
        cert,_=check_time(table,q,possible[mid])
        if cert is None:
            lo=mid
        else:
            hi=mid
    time=possible[hi] if hi<len(possible) else None
    tests=check_time(table,q,time)[0] if time is not None else None
    failed_at=time-1 if time is not None else max(possible,default=0)
    return {"absences":q,"minutes":time,"tests":tests,"blocked_at":failed_at,
            "obstruction":check_time(table,q,failed_at)[1]}


def verify(table,q,report):
    """The verifier needs no matching algorithm, search, or absent-set enumeration."""
    valid(table,q)
    require(type(report) is dict and set(report)==
        {"absences","minutes","tests","blocked_at","obstruction"},"Bad report fields")
    require(type(report["absences"]) is int and report["absences"]==q,"Wrong absence budget")
    t,tests=report["minutes"],report["tests"]
    if t is None:
        require(tests is None,"Unexpected tests")
        below=max((v for row in table.values() for v in row.values()),default=0)
    else:
        require(type(t) is int and t>=0,"Invalid response time")
        below=t-1
        require(type(tests) is dict and (set(tests)==set(table) if q else
                len(tests)==1 and set(tests)<=set(table)), "Missing anchor task")
        for anchor,data in tests.items():
            require(type(data) is dict and set(data)=={"base","duplicates"},"Bad anchor record")
            base,extra=data["base"],data["duplicates"]
            require(type(base) is dict and set(base)==set(table),"Missing base assignment")
            require(type(extra) is list and len(extra)==q,"Missing extra slots")
            values=list(base.values())+extra
            require(all(type(w) is str for w in values) and len(set(values))==len(values),
                    "Resource reused")
            for j,w in list(base.items())+[(anchor,w) for w in extra]:
                require(w in table[j] and table[j][w]<=t,"Ineligible assignment")
    require(type(report["blocked_at"]) is int and report["blocked_at"]==below,"Wrong lower test")
    obs=report["obstruction"]
    require(type(obs) is dict and set(obs)=={"jobs","eligible","absent"},"Missing obstruction")
    jobs,absent=obs["jobs"],obs["absent"]
    require(type(jobs) is list and jobs and all(type(x) is str for x in jobs) and
            len(set(jobs))==len(jobs) and set(jobs)<=set(table),"Invalid deficient task set")
    pool={w for j in jobs for w,tj in table[j].items() if tj<=below}
    require(type(absent) is list and all(type(w) is str for w in absent) and
            len(set(absent))==len(absent)<=q and set(absent)<=pool,"Invalid absence witness")
    require(obs["eligible"]==sorted(pool) and len(pool-set(absent))<len(jobs),
            "No strict shortage")

def dispatch(table,q,t,absent):
    require(t is not None,"No robust solution")
    require(len(set(absent))==len(absent)<=q,"Absences exceed the certified budget or repeat")
    require(set(absent)<={w for row in table.values() for w in row},"Unknown resource")
    edges={j:[w for w in pool if w not in absent] for j,pool in eligible(table,t).items()}
    allocation,_=match(edges,list(edges))
    require(allocation is not None,"No dispatch found")
    return dict(zip(edges,allocation))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("absences",type=int)
    op=p.add_mutually_exclusive_group()
    op.add_argument("--save",type=Path)
    op.add_argument("--verify",type=Path)
    p.add_argument("--absent",nargs="*")
    a=p.parse_args()
    table=read(a.input)
    result=read(a.verify) if a.verify else solve(table,a.absences)
    verify(table,a.absences,result)
    if a.save:
        with a.save.open("x",encoding="utf-8") as f:
            json.dump(result,f,indent=2)
            f.write("\n")
    t=result["minutes"]
    if t is None:
        print("Coverage impossible even with all listed times allowed.")
    else:
        print("Least guaranteed time:",t,"minutes")
    if result["blocked_at"]>=0:
        print("Shortage at",result["blocked_at"],"minutes:",result["obstruction"])
    if a.absent is not None:
        print("Dispatch:",dispatch(table,a.absences,t,a.absent))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError) as e:
        sys.exit(str(e))

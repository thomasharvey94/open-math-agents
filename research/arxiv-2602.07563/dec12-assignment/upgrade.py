"""Minimum-cost response improvements with separately verifiable optimality."""
import argparse
import json
from pathlib import Path
import sys
from reserve import check_time, read, require, solve, valid, verify


def inputs(table, options, q, minutes):
    valid(table,q)
    require(type(minutes) is int and minutes>=0,"Need a nonnegative integer deadline")
    require(type(options) is dict,"Supply named options")
    for a,opt in options.items():
        require(type(a) is str and a.strip() and type(opt) is dict and set(opt)=={"cost","times"},
                "Each named option needs a cost and times")
        require(type(opt["cost"]) is int and opt["cost"]>=0,"Invalid cost")
        valid(opt["times"],q)
        require(opt["times"].keys()<=table.keys(),"Unknown job in options")


def combine(table,options,plan):
    result={j:row.copy() for j,row in table.items()}
    for a in plan:
        for j,row in options[a]["times"].items():
            for w,t in row.items():
                result[j][w]=min(t,result[j].get(w,t))
    return result


def pool(table,jobs,t):
    return {w for j in jobs for w,v in table.get(j,{}).items() if v<=t}


def hits(options,available,jobs,workers,t):
    return [a for a in available if pool(options[a]["times"],jobs,t)-workers]


def cost(options,plan):
    return sum(options[a]["cost"] for a in plan)


def price(table,options,available,q,t):
    """Grow nonnegative cut prices until tight options suffice or a cut is unreachable."""
    left={a:options[a]["cost"] for a in available}
    rows=[]
    while True:
        tight=[a for a in left if left[a]==0]
        current=combine(table,options,tight)
        _,gap=check_time(current,q,t)
        if not gap:
            return rows,tight
        jobs,workers=gap["jobs"],gap["eligible"]
        candidates=hits(options,available,jobs,set(workers),t)
        if not candidates:
            return [{"jobs":jobs,"pool":workers,"price":None}],None
        amount=min(left[a] for a in candidates)
        if amount<=0:
            raise ArithmeticError("Tight option missed")
        rows.append({"jobs":jobs,"pool":workers,"price":amount})
        for a in candidates:
            left[a]-=amount


def minimize(table,options,q,t):
    inputs(table,options,q,t)
    best=None
    plan=None
    # At a branch, one child for each possible first option crossing a shortage.
    def search(current,selected,available,paid):
        nonlocal best,plan
        if best is not None and paid>=best:
            return {"rows":[]}
        rows,tight=price(current,options,available,q,t)
        if tight is None:
            return {"rows":rows}
        for a in sorted(tight,key=lambda a:-options[a]["cost"]):
            trial=[b for b in tight if a!=b]
            if check_time(combine(current,options,trial),q,t)[0] is not None:
                tight=trial
        value=paid+cost(options,tight)
        if best is None or value<best:
            plan=selected+tight
            best=value
        if paid+sum(r["price"] for r in rows)>=best:
            return {"rows":rows}
        _,gap=check_time(current,q,t)
        jobs=gap["jobs"]
        candidates=hits(options,available,jobs,set(gap["eligible"]),t)
        branches={}
        later=available.copy()
        for a in candidates:
            later.remove(a)
            branches[a]=search(combine(current,options,[a]),selected+[a],later.copy(),
                               paid+options[a]["cost"])
        return {"jobs":jobs,"branches":branches}
    lower=search(table,[],sorted(options,key=lambda a:(options[a]["cost"],a)),0)
    witness=solve(combine(table,options,plan),q) if plan is not None else None
    return {"absences":q,"deadline":t,"cost":best,"plan":plan,"witness":witness,"lower":lower}


def audit(table,options,q,t,report):
    """Check lower and upper certificates without solving any matching problems."""
    inputs(table,options,q,t)
    require(type(report) is dict and set(report)==
            {"plan","absences","deadline","cost","witness","lower"},"Incorrect report fields")
    require(type(report["absences"]) is int and type(report["deadline"]) is int and
            (q,t)==(report["absences"],report["deadline"]),"Incorrect question")
    bound=report["cost"]
    plan=report["plan"]
    def names(xs,allowed):
        require(type(xs) is list and all(type(x) is str and x in allowed for x in xs) and
                len(xs)==len(set(xs)),"Unexpected names")
    if bound is None:
        require(plan is None and report["witness"] is None,"Unexpected plan")
    else:
        names(plan,options)
        require(type(bound) is int and bound==cost(options,plan),"Cost mismatch")
        verify(combine(table,options,plan),q,report["witness"])
        minute=report["witness"]["minutes"]
        require(minute is not None and minute<=t,"Plan misses deadline")
    def visit(node,current,available,paid):
        require(type(node) is dict,"Missing certificate")
        if "rows" in node:
            require(type(node["rows"]) is list,"Missing prices")
            total=0
            used={a:0 for a in available}
            for row in node["rows"]:
                require(type(row) is dict and set(row)=={"jobs","pool","price"},"Incorrect cut")
                jobs=row["jobs"]
                names(jobs,current)
                require(type(row["pool"]) is list and all(type(w) is str for w in row["pool"]),
                        "Incorrect worker pool")
                workers=set(row["pool"])
                require(jobs and pool(current,jobs,t)<=workers and len(workers)<len(jobs)+q,
                        "No shortage")
                crossed=hits(options,available,jobs,workers,t)
                value=row["price"]
                if value is None:
                    require(not crossed,"Cut can be crossed")
                    return
                require(type(value) is int and value>=0,"Negative or invalid price")
                total+=value
                for a in crossed:
                    used[a]+=value
                    require(used[a]<=options[a]["cost"],"Option charged above cost")
            require(bound is not None and paid+total>=bound,"Insufficient lower bound")
            return
        require(set(node)=={"jobs","branches"} and type(node["branches"]) is dict,"Bad branch")
        jobs=node["jobs"]
        names(jobs,current)
        workers=pool(current,jobs,t)
        require(jobs and len(workers)<len(jobs)+q,"Invalid branch shortage")
        order=sorted(hits(options,available,jobs,workers,t),key=lambda a:(options[a]["cost"],a))
        require(set(order)==set(node["branches"]),"Omitted branch")
        remaining=available.copy()
        for a in order:
            remaining.remove(a)
            visit(node["branches"][a],combine(current,options,[a]),remaining.copy(),
                  paid+options[a]["cost"])
    visit(report["lower"],table,set(options),0)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix",type=Path)
    parser.add_argument("options",type=Path)
    parser.add_argument("absences",type=int)
    parser.add_argument("minutes",type=int)
    out=parser.add_mutually_exclusive_group()
    out.add_argument("--save",type=Path)
    out.add_argument("--verify",type=Path)
    parser.add_argument("--matrix-out",type=Path)
    args=parser.parse_args()
    table=read(args.matrix)
    options=read(args.options)
    data=(table,options,args.absences,args.minutes)
    report=read(args.verify) if args.verify else minimize(*data)
    audit(*data,report)
    def save(path,data):
        with path.open("x",encoding="utf-8") as f:
            json.dump(data,f,indent=2)
            f.write("\n")
    if args.save:
        save(args.save,report)
    if report["plan"] is None:
        print("No package can meet this deadline.")
    else:
        print("Least cost:",report["cost"],"Options:",report["plan"])
        print("Guaranteed minutes:",report["witness"]["minutes"])
        if args.matrix_out:
            save(args.matrix_out,combine(table,options,report["plan"]))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError) as e:
        sys.exit(str(e))

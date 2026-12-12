"""Exhaustively design line-sum measurements for 4-by-4 QA phantoms."""
from itertools import combinations, product
import json
from pathlib import Path
import sys

VIEWS = [(1, 1), (1, -1), (1, 2), (1, -2), (2, 1), (2, -1)]
GAIN = 4
TOL = 1


def phantoms():
    rows = ["".join(r) for r in product("01", repeat=4) if r.count("1") == 2]
    return [list(m) for m in product(rows, repeat=4)
            if all(c.count("1") == 2 for c in zip(*m))]


def scan(mask, view):
    a, b = view
    result = [0] * (1 + 3*(abs(a)+abs(b)))
    for y, row in enumerate(mask):
        for x, bit in enumerate(row):
            result[a*x+b*y-3*min(0,b)] += GAIN * int(bit)
    return result


def readings(m):
    return [scan(m, v) for v in VIEWS]


def signature(read, indices):
    return [value for i in indices for value in read[i]]


def decode(data, indices, obs, errors):
    """Return all masks consistent with an observation and fault budget."""
    if not isinstance(errors,int) or errors < 0:
        raise ValueError("Fault budget must be a nonnegative integer.")
    if not all(isinstance(x,int) for x in obs):
        raise ValueError("Use integer readings.")
    if len(set(indices))!=len(indices) or not set(indices)<=set(range(len(VIEWS))):
        raise ValueError("Invalid view selection.")
    compatible=[]
    for j, read in enumerate(data["readings"]):
        preds=signature(read, indices)
        if len(preds)!=len(obs):
            raise ValueError("Wrong number of readings.")
        if sum(abs(x-y)>TOL for x,y in zip(obs,preds))<=errors:
            compatible.append(j)
    return compatible


def collision(u,v):
    """Minimax shared observation. All readings use counts times four."""
    if len(u)!=len(v):
        raise ValueError("Mismatched observation lengths.")
    obs=[]
    differing=0
    for a,b in zip(u,v):
        if a==b:
            obs.append(a)
        else:
            obs.append((a,b)[differing%2])
            differing+=1
    return obs


def design():
    masks=phantoms()
    scans=list(map(readings,masks))
    pairs=list(combinations(range(len(masks)),2))
    gaps=[[sum(abs(a-b)>2*TOL for a,b in zip(u,v))
           for u,v in zip(scans[i],scans[j])] for i,j in pairs]
    plans=[]
    for code in range(1<<len(VIEWS)):
        indices=[i for i in range(len(VIEWS)) if code>>i&1]
        best, pair=min((sum(row[i] for i in indices),pair) for row,pair in zip(gaps,pairs))
        plans.append(dict(id=code,views=indices,bins=sum(len(scans[0][i]) for i in indices),
                          distance=best,errors=(best-1)//2,pair=list(pair)))
    return dict(views=[list(v) for v in VIEWS],masks=masks,readings=scans,plans=plans)


if __name__=="__main__":
    data=design()
    path=Path(__file__).with_name("projection.json")
    if "--verify" in sys.argv:
        if data!=json.loads(path.read_text()):
            raise ArithmeticError("Projection table changed")
    else:
        path.write_text(json.dumps(data,separators=(",",":"))+"\n",encoding="ascii")
    for k in range(1,7):
        options=[p for p in data["plans"] if len(p["views"])==k]
        opt=max(options,key=lambda p:(p["distance"],-p["bins"]))
        print(k,opt)
    print("best cost by allowed errors")
    for e in range(11):
        print(e,min((p["bins"],p["views"]) for p in data["plans"] if p["errors"]>=e))

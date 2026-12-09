"""Verify weighted tree bounds using only integers and rational arithmetic."""
from fractions import Fraction
from math import isqrt,prod
import json
from pathlib import Path
import sys


def require(test,message):
    if not test:
        raise ValueError(message)


def certify(data):
    terminals=data["terminals"]
    n=len(terminals)
    require(n>=2,"at least two terminals")
    points=[r["location"] for r in terminals]
    weights=[r["population"] for r in terminals]
    dims=len(points[0])
    W=sum(weights)
    require(dims>0 and all(len(p)==dims and all(type(x) is int for x in p) for p in points),
            "coordinates must be integer metres")
    require(all(type(w) is int and w>0 for w in weights),"invalid population")
    signatures=set()
    reports=[]
    for candidate in data["candidates"]:
        edges=[tuple(e) for e in candidate["tree"]]
        vertex_count=2*n-2
        require(len(edges)==vertex_count-1,"wrong edge count")
        neighbors=[set() for _ in range(vertex_count)]
        for i,j in edges:
            require(0<=i<vertex_count and 0<=j<vertex_count and i!=j,"invalid endpoints")
            require(j not in neighbors[i],"duplicate edge")
            neighbors[i].add(j)
            neighbors[j].add(i)
        require(all(len(adj)==(1 if i<n else 3) for i,adj in enumerate(neighbors)),"invalid degrees")
        def component(start,skip=None):
            stack=[start]
            seen={start}
            while stack:
                i=stack.pop()
                for j in neighbors[i]:
                    if j not in seen and {i,j}!=skip:
                        seen.add(j)
                        stack.append(j)
            return seen
        require(len(component(0))==vertex_count,"disconnected tree")
        internal=candidate["internal_micrometres"]
        require(len(internal)==n-2 and all(len(p)==dims and all(type(v) is int for v in p) for p in internal),
                "invalid internal points")
        layout=[[10**6*v for v in p] for p in points]+internal
        loads=candidate["loads"]["numerators"]
        den=candidate["loads"]["denominator"]
        require(type(den) is int and den>0 and len(loads)==n,"invalid dual encoding")
        require(all(len(p)==dims and all(type(v) is int for v in p) for p in loads),"invalid load")
        require(all(sum(column)==0 for column in zip(*loads)),"unbalanced loads")
        signature=[]
        upper=Fraction(0)
        for i,j in edges:
            side=component(i,{i,j}) & set(range(n))
            if n-1 in side:
                side=set(range(n))-side
            signature.append(sum(1<<t for t in side))
            m=sum(weights[t] for t in side)
            cap2=m*(W-m)
            sqnorm=sum(sum(loads[t][k] for t in side)**2 for k in range(dims))
            require(W**2*sqnorm<=den**2*cap2,"cut capacity exceeded")
            distance2=sum((a-b)**2 for a,b in zip(layout[i],layout[j]))
            rad=cap2*distance2
            floor=isqrt(rad)
            upper+=Fraction(floor+int(floor**2<rad),W*10**6)
        signature=tuple(sorted(signature))
        require(signature not in signatures,"duplicate labelled topology")
        signatures.add(signature)
        lower=Fraction(sum(a*b for p,q in zip(points,loads) for a,b in zip(p,q)),den)
        require(lower<=upper,"primal/dual inconsistency")
        reports.append((lower,upper,signature))
    require(len(signatures)==prod(range(1,2*n-4,2)),"missing labelled binary topologies")
    return reports


if __name__=="__main__":
    filename=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("oregon-certificate.json")
    r=certify(json.loads(filename.read_text(encoding="utf-8")))
    best=min(range(len(r)),key=lambda i:r[i][1])
    global_lower=min(row[0] for row in r)
    upper=r[best][1]
    alternatives=sum(row[0]<=upper for row in r)
    print("Verified topologies:",len(r))
    print("Global normalized cost in metres (outward rounded to micrometres):",
          (global_lower*10**6).__floor__()/10**6,(upper*10**6).__ceil__()/10**6)
    print("Best witness index:",best,"topologies still compatible with its bound:",alternatives)
    print("Relative certified gap:",float((upper-global_lower)/upper))

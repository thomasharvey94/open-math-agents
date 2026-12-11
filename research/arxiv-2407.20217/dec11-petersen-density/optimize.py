"""Find supporting points for upper bounds on weighted cographic independence counts."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
import networkx as nx
import numpy as np

HERE=Path(__file__).parent


def forests(g):
    edges=sorted(tuple(sorted(e)) for e in g.edges())
    # Enumerate the spanning trees once. A failed set preserves connectivity
    # exactly when it is contained in a complement of a spanning tree.
    bases=set()
    for retained in combinations(range(15),9):
        labels=list(range(10))
        for e in retained:
            u,v=edges[e]
            i,j=labels[u],labels[v]
            if i==j:
                break
            labels=[i if a==j else a for a in labels]
        else:
            bases.add(tuple(sorted(set(range(15))-set(retained))))
    return {k:sorted({s for b in bases for s in combinations(b,k)}) for k in range(1,7)}


def supporting_point(monomials, reference):
    data=np.array(monomials)
    k=data.shape[1]
    u=np.ones(15)
    for step in range(201):
        a=[max(1,round(float(v)*1000000)) for v in u]
        if step==0:
            a=[1]*15
        if step<3 or step%5==0:
            gradient=[0]*15
            val=0
            for s in monomials:
                w=prod(a[i] for i in s)
                val+=w
                for i in s:
                    gradient[i]+=w//a[i]
            num=(15*max(gradient))**k
            den=k**k*val**(k-1)
            if num<=den*reference:
                return a,num==den*reference,num/den
        mass=u[data].prod(axis=1)
        shares=np.bincount(data.ravel(),weights=np.repeat(mass,k),minlength=15)
        u=15*shares/(k*mass.sum())
    return None,False,num/den


if __name__=="__main__":
    graphs=nx.read_graph6(HERE/"cubic10.g6")
    pc=forests(nx.petersen_graph())
    reference={k:len(v) for k,v in pc.items()}
    print("Petersen",reference)
    witness={}
    for g in graphs:
        if nx.edge_connectivity(g)<3:
            continue
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        monos=forests(g)
        witness[key]={}
        for k in range(1,7):
            a,equal,upper=supporting_point(monos[k],reference[k])
            witness[key][k]=a
            if a is None:
                print("failure",key,k,upper,reference[k],flush=True)
        print(key,len(monos[6]),"certificate",sum(v is not None for v in witness[key].values()),flush=True)
    (HERE/"tangents.json").write_text(json.dumps(witness,indent=2)+"\n")

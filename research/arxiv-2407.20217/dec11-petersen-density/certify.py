"""Verify integer supporting inequalities without numerical optimization."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
import networkx as nx

HERE=Path(__file__).parent
TARGET=(1,15,105,445,1230,2172,2000)


def mincut(g):
    """Unoriented vertex cuts, one side always contains vertex 0."""
    return min(sum(((mask>>u)^(mask>>v))&1 for u,v in g.edges())
               for mask in range(1,(1<<10)-1,2))


def independence(g):
    """Test retained-edge connectivity directly for each deletion mask."""
    edges=sorted(tuple(sorted(e)) for e in g.edges())
    out=[[] for _ in range(7)]
    for k in range(7):
        for failed in combinations(range(15),k):
            labels=list(range(10))
            for i,(u,v) in enumerate(edges):
                if i not in failed and labels[u]!=labels[v]:
                    a,b=labels[u],labels[v]
                    labels=[a if x==b else x for x in labels]
            if len(set(labels))==1:
                out[k].append(failed)
    return out


def audit():
    candidates=nx.read_graph6(HERE/"cubic10.g6")
    assert len(candidates)==19
    if (HERE/"cubic10-nauty.g6").exists():
        other=nx.read_graph6(HERE/"cubic10-nauty.g6")
        assert len(other)==19
        assert all(sum(nx.is_isomorphic(g,h) for h in other)==1 for g in candidates)
    witness=json.loads((HERE/"tangents.json").read_text())
    rows=[]
    for g in candidates:
        assert g.number_of_nodes()==10 and all(d==3 for _,d in g.degree())
        if mincut(g)<3:
            continue
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        families=independence(g)
        is_petersen=nx.is_isomorphic(g,nx.petersen_graph())
        if is_petersen:
            assert tuple(map(len,families))==TARGET
        else:
            assert len(families[6])<TARGET[6]
        ratios=[]
        for k in range(1,7):
            point=witness[key][str(k)]
            assert len(point)==15 and all(isinstance(a,int) and a>0 for a in point)
            val=0
            grad=[0]*15
            for deleted in families[k]:
                val+=prod(point[j] for j in deleted)
                for i in deleted:
                    grad[i]+=prod(point[j] for j in deleted if i!=j)
            assert sum(x*y for x,y in zip(point,grad))==k*val
            a,b=(15*max(grad))**k,k**k*val**(k-1)
            assert a<=TARGET[k]*b
            ratios.append((1000*a+b-1)//b)
        rows.append((key,len(families[6]),ratios))
    assert len(rows)==14 and set(witness)=={r[0] for r in rows}
    for key,trees,values in rows:
        print(key,"unweighted spanning trees",trees,"upper bounds in thousandths",*values[2:])
    print("84 exact supporting inequalities passed")


if __name__=="__main__":
    audit()

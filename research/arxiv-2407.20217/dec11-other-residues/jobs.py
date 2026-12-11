"""Construct exhaustive finite subproblems and check the edge-symmetry reduction."""
from math import comb
from fractions import Fraction as Q
from pathlib import Path
import json
import networkx as nx
from residues import HERE,c,templates,first


def extreme_representatives(g,E):
    maps=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    assert all(set(m.values())==set(g) and all(g.has_edge(m[u],m[v]) for u,v in E) for m in maps)
    free=set(range(len(E)));reps=[]
    while free:
        i=min(free);u,v=E[i];reps.append(i)
        orbit={E.index(tuple(sorted((m[u],m[v])))) for m in maps}
        free-=orbit
    return reps


def main():
    values=templates()
    points=json.loads((c.HERE/'improved.json').read_text())
    jobs=[]
    for num,g in enumerate(nx.read_graph6(c.DENSITY/'cubic10.g6')):
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        if key not in points:continue
        E=sorted(tuple(sorted(e)) for e in g.edges())
        reps=extreme_representatives(g,E)
        family=c.independence(g)
        for k in range(4,7):
            v,grad=c.tangent(family[k],points[key][str(k)])
            U=Q((15*max(grad))**k,k**k*v**(k-1))
            for r in range(2,14):
                co=values[r][k]
                for q in range(1,first(co,U,k,r)):
                    target=sum(t*q**(k-i) for i,t in enumerate(co))
                    jobs.append([num,k,q,r,target,*[a for pair in E for a in pair],len(reps),*reps])
    p=HERE/'jobs.txt'
    p.write_text(''.join(' '.join(map(str,row))+'\n' for row in jobs),encoding='ascii')
    print(len(jobs),'finite problems',sum(x[35] for x in jobs),'edge orbits')


if __name__=='__main__':main()

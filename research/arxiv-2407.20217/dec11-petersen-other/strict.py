"""Strict sixth-coefficient comparison, classifying the contractions that tie."""
from fractions import Fraction as Q
import json
import sys
import networkx as nx
import certificate as c


def main(make):
    archive=c.HERE/'strict.json'
    trees={} if make else json.loads(archive.read_text())
    points=json.loads((c.HERE/'improved.json').read_text())
    p=nx.petersen_graph()
    contraction=nx.contracted_edge(p,next(iter(p.edges())),self_loops=False)
    equality=[]
    for g in nx.read_graph6(c.DENSITY/'cubic10.g6'):
        key=nx.to_graph6_bytes(g,header=False).decode().strip()
        if key not in points:continue
        f=c.independence(g)[6]
        a=points[key]['6']
        val,grad=c.tangent(f,a)
        U=Q((15*max(grad))**6,6**6*val**5)
        for s in (-1,1):
            for q in (1,2):
                m=15*q+s;goal=2000*q**6+s*800*q**5
                if U*Q(m,15)**6<goal:break
                tag=f'{key}/{q}/{s}'
                witness_edges=[]
                def allowed(x,value):
                    assert q==1 and s==-1 and value==goal
                    assert x.count(0)==1 and x.count(1)==14
                    edge=sorted(tuple(sorted(e)) for e in g.edges())[x.index(0)]
                    assert nx.is_isomorphic(nx.contracted_edge(g,edge,self_loops=False),contraction)
                    witness_edges.append(edge)
                    return True
                if make:
                    import numpy as np
                    trees[tag]=c.find_tree(f,6,m,[0]*15,[m]*15,goal-1,np.array(f),allowed)
                witness_edges.clear()
                c.verify_tree(trees[tag],f,6,m,[0]*15,[m]*15,goal-1,allowed)
                equality.extend((key,e) for e in witness_edges)
            else:raise AssertionError("Missing strict tail")
    assert equality
    if make:archive.write_text(json.dumps(trees,separators=(',',':'))+'\n',encoding='utf8')
    print("Every sixth-coefficient tie is the Petersen one-edge contraction:",equality)


if __name__=='__main__':main('--find' in sys.argv)

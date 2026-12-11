"""Enumerate every connected simple cubic graph on ten vertices by breadth-first labeling."""
from itertools import combinations
import networkx as nx


def cubic_ten():
    reps=[]
    adj=[set() for _ in range(10)]
    def visit(i,seen):
        if i==10:
            g=nx.Graph()
            g.add_nodes_from(range(10))
            g.add_edges_from((u,v) for u in range(10) for v in adj[u] if u<v)
            if all(not nx.is_isomorphic(g,h) for h in reps):
                reps.append(g)
            return
        if i>=seen:
            return
        free=3-len(adj[i])
        options=[v for v in range(i+1,seen) if v not in adj[i] and len(adj[v])<3]
        for old in range(free+1):
            fresh=free-old
            if seen+fresh>10:
                continue
            for near in combinations(options,old):
                others=(*near,*range(seen,seen+fresh))
                for v in others:
                    adj[i].add(v); adj[v].add(i)
                visit(i+1,seen+fresh)
                for v in others:
                    adj[i].remove(v); adj[v].remove(i)
    visit(0,1)
    assert len(reps)==19
    return reps


if __name__=="__main__":
    from pathlib import Path
    reps=cubic_ten()
    print(len(reps),sum(nx.edge_connectivity(g)==3 for g in reps))
    Path(__file__).with_name("cubic10.g6").write_bytes(b"".join(
        nx.to_graph6_bytes(g,header=False) for g in reps))

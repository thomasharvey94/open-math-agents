"""Exact comparison against every network using only the supplied terminal sites."""
from fractions import Fraction
from itertools import product
import json
from math import isqrt
from pathlib import Path


def decode(word,n):
    degree=[1]*n
    for j in word: degree[j]+=1
    edges=[]
    for j in word:
        i=next(k for k in range(n) if degree[k]==1)
        edges.append((i,j))
        degree[i]-=1
        degree[j]-=1
    edges.append(tuple(i for i,x in enumerate(degree) if x))
    return edges


def tree_cost(terminals,edges):
    n=len(terminals)
    W=sum(t["population"] for t in terminals)
    adj=[[] for _ in terminals]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    lower,upper=0,0
    def walk(i,parent):
        nonlocal lower,upper
        m=terminals[i]["population"]
        for j in adj[i]:
            if j==parent: continue
            total=walk(j,i)
            m+=total
            dsq=sum((a-b)**2 for a,b in zip(terminals[i]["location"],terminals[j]["location"]))
            rad=total*(W-total)*dsq*10**12
            floor=isqrt(rad)
            lower+=floor
            upper+=floor+int(floor**2<rad)
        return m
    if walk(0,-1)!=W or len(edges)!=n-1: raise ValueError("invalid tree")
    return Fraction(lower,W*10**6),Fraction(upper,W*10**6)


def best_existing(terminals):
    n=len(terminals)
    lo,hi,best=None,None,None
    for word in product(range(n),repeat=n-2):
        tree=decode(word,n)
        low,high=tree_cost(terminals,tree)
        lo=low if lo is None else min(lo,low)
        if hi is None or high<hi:
            hi=high
            best=tree
    return lo,hi,best


if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("oregon-certificate.json").read_text())
    low,high,tree=best_existing(data["terminals"])
    print("All",len(data["terminals"])**(len(data["terminals"])-2),"terminal-only trees checked")
    print("Normalized cost (metres):",float(low),float(high))
    print("Edges:",tree)

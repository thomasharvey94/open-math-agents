"""Direct checks independent of the partition-table and isomorphism algorithms."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb


def components(n, edges, mask):
    graph=[set() for _ in range(n)]
    for i,(v,w) in enumerate(edges):
        if mask>>i&1:
            graph[v].add(w)
            graph[w].add(v)
    ids={}
    count=0
    for v in range(n):
        if v in ids:
            continue
        todo=[v]
        ids[v]=count
        while todo:
            for w in graph[todo.pop()]:
                if w not in ids:
                    ids[w]=count
                    todo.append(w)
        count+=1
    return ids,count


def first_raw_negative():
    n=8
    edges=[(0,2),(0,3),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),
           (2,4),(2,5),(3,4),(3,5)]
    coeff=Counter()
    full=(1<<len(edges))-1
    for a in range(full+1):
        pa,ka=components(n,edges,a)
        pb,kb=components(n,edges,full^a)
        x=int(pa[4]==pa[5])-int(pb[4]==pb[5])
        y=int(pa[6]==pa[7])-int(pb[6]==pb[7])
        coeff[ka+kb]+=x*y
    raw={k:v//2 for k,v in coeff.items() if v}
    assert raw=={4:16,5:-20,6:22,7:31,8:10,9:1}
    print('Eight-site raw q-coefficients:',sorted(raw.items()))


def five_core_direct():
    n=5
    edges=list(combinations(range(n),2))
    types=[]
    for mask in range(1<<len(edges)):
        part,k=components(n,edges,mask)
        types.append((part[0]==part[1],part[2]==part[3],k,
                      sum(3**i for i in range(len(edges)) if mask>>i&1)))
    raw=Counter()
    # Directly multiply Z11 Z00 and Z10 Z01 without quotienting any edges
    # or using graph isomorphism, including all repeated-use monomials.
    groups=[[v for v in types if (v[0],v[1])==query]
            for query in ((True,True),(False,False),(True,False),(False,True))]
    for first,second,sign in ((groups[0],groups[1],1),(groups[2],groups[3],-1)):
        for _,_,ka,ea in first:
            for _,_,kb,eb in second:
                raw[ea+eb,ka+kb]+=sign
    nonzero=[(e,k,v) for (e,k),v in raw.items() if v]
    assert len(nonzero)==16005 and min(v for _,_,v in nonzero)>0
    print('K5 independent direct multiplication verified 16,005 nonzero raw coefficients.')


if __name__=='__main__':
    five_core_direct()
    first_raw_negative()

"""Eight- and nine-terminal sparse reliability designs, excess five."""

from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import struct
import subprocess
import time
import argparse
import json


@cache
def pairs(n):
    return tuple(combinations(range(n), 2))


@cache
def compositions(total, parts):
    if parts == 1:
        return ((total,),)
    return tuple((first,)+rest for first in range(total+1)
                 for rest in compositions(total-first, parts-1))


def matrix(n, edges):
    a = [[0]*n for _ in range(n)]
    for (i,j), w in zip(pairs(n),edges,strict=True):
        a[i][j] = a[j][i] = w
    return a


@cache
def candidate_orders(groups):
    return tuple(tuple(v for cell in choices for v in cell)
                 for choices in product(*(permutations(g) for g in groups)))


def canon(a):
    """Return a canonical multiplicity vector and the number of automorphisms."""
    n = len(a)
    signatures = defaultdict(list)
    for v,row in enumerate(a):
        signatures[tuple(sorted(row))].append(v)
    groups = tuple(tuple(signatures[s]) for s in sorted(signatures))
    # Iterated equitable refinement is invariant under vertex relabeling.
    # Only cells with a final color tie need permutations.
    while True:
        refined = []
        for group in groups:
            if len(group)==1:
                refined.append(group)
                continue
            parts = defaultdict(list)
            for v in group:
                sig = tuple(tuple(sorted(a[v][w] for w in cell)) for cell in groups)
                parts[sig].append(v)
            refined.extend(tuple(parts[key]) for key in sorted(parts))
        if len(refined)==len(groups):
            break
        groups = tuple(refined)
    best = None
    ties = 0
    for order in candidate_orders(groups):
        code = tuple(a[order[i]][order[j]] for i,j in pairs(n))
        if best is None or code < best:
            best, ties = code, 1
        elif code == best:
            ties += 1
    return best, ties


def bounded(total,lower,upper):
    if not lower:
        if total==0:
            yield ()
        return
    lo=max(lower[0], total-sum(upper[1:]))
    hi=min(upper[0], total-sum(lower[1:]))
    for k in range(lo,hi+1):
        for tail in bounded(total-k,lower[1:],upper[1:]):
            yield (k,)+tail


def grow(n,parents,maximum,final):
    children = {}
    for parent in parents:
        base = matrix(n-1,parent)
        degrees = tuple(map(sum,base))
        spare = maximum-sum(parent)
        target = (spare,) if final else range(max(degrees),spare+1)
        lo = tuple(max(0,2-d) if final else 0 for d in degrees)
        for added in target:
            hi = tuple(added-d for d in degrees)
            if added < max(degrees) or sum(lo)>added or sum(hi)<added or any(a>b for a,b in zip(lo,hi)):
                continue
            for incident in bounded(added,lo,hi):
                a = [row+[w] for row,w in zip(base,incident)] + [list(incident)+[0]]
                code,aut = canon(a)
                children[code] = aut
    return children


def candidates(n,m):
    caps=[0]*(n+1)
    caps[n]=m
    for k in range(n,1,-1):
        caps[k-1]=caps[k]-(2*caps[k]+k-1)//k
    graphs={():1}
    for k in range(2,n+1):
        graphs=grow(k,graphs,caps[k],k==n)
    return graphs


def connected(a):
    seen = {0}
    queue = [0]
    while queue:
        v = queue.pop()
        for w,wt in enumerate(a[v]):
            if wt and w not in seen:
                seen.add(w)
                queue.append(w)
    return len(seen) == len(a)


def labelled_min_two(n,m):
    """Inclusion-exclusion on the labelled vertices of degree at most one."""
    total = 0
    for bad in range(n+1):
        good = n-bad
        for pairs_bad in range(bad//2+1):
            match = factorial(bad)//(factorial(bad-2*pairs_bad)*2**pairs_bad*factorial(pairs_bad))
            for singles in range(bad-2*pairs_bad+1):
                left = m-pairs_bad-singles
                if left<0:
                    continue
                slots = comb(good,2)
                internal = comb(slots+left-1,left) if slots else int(left==0)
                total += ((-1)**bad*comb(n,bad)*match*comb(bad-2*pairs_bad,singles)
                          *good**singles*internal)
    return total


def direct(n,edge):
    """Independent check of all coefficients by enumerating physical edge states."""
    physical = [pair for pair,w in zip(pairs(n),edge) for _ in range(w)]
    ways = []
    for s in range(n-1,len(physical)+1):
        count = 0
        for active in combinations(physical,s):
            roots=list(range(n))
            for i,j in active:
                while roots[i]!=i:
                    i=roots[i]
                while roots[j]!=j:
                    j=roots[j]
                roots[i]=j
            count += sum(roots[i]==i for i in range(n))==1
        ways.append(count)
    return tuple(ways)


def petersen(targets,n):
    edges = ([(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)]
             + [(5+i,5+(i+2)%5) for i in range(5)])
    witnesses={}
    for zero in combinations(range(15),10-n):
        labels=list(range(10))
        for k in zero:
            u,v=edges[k]
            old,new=labels[v],labels[u]
            labels=[new if x==old else x for x in labels]
        unique=sorted(set(labels))
        if len(unique)!=n:
            continue
        a=[[0]*n for _ in range(n)]
        for k,(u,v) in enumerate(edges):
            if k not in zero:
                i,j=unique.index(labels[u]),unique.index(labels[v])
                if i==j:
                    break
                a[i][j]+=1
                a[j][i]+=1
        else:
            c,_=canon(a)
            if c in targets:
                witnesses.setdefault(c,[edges[k] for k in zero])
    return witnesses


def verify(n,exe):
    m=n+5
    graphs=candidates(n,m)
    labelled=sum(factorial(n)//a for a in graphs.values())
    assert labelled==labelled_min_two(n,m)
    payload=b''.join(map(bytes,graphs))
    packed=subprocess.run([str(exe),str(n)],input=payload,stdout=subprocess.PIPE,check=True).stdout
    hist,label,examples=Counter(),Counter(),defaultdict(list)
    disconnected=0
    for idx,((edge,aut),v) in enumerate(zip(graphs.items(),struct.iter_unpack('<7H',packed),strict=True)):
        if v[-1]==0:
            assert not any(v) and not connected(matrix(n,edge))
            disconnected+=1
            continue
        assert v[-1]==1 and v[0]>0
        if idx%4001==0:
            assert direct(n,edge)==v
        hist[v]+=1
        label[v]+=factorial(n)//aut
        examples[v].append(edge)
    front=[]
    for v in sorted(hist,reverse=True):
        if not any(all(a>=b for a,b in zip(u,v)) for u in front):
            front.append(v)
    win={edge for v in front for edge in examples[v]}
    witnesses=petersen(win,n)
    for v in front:
        for edge in examples[v]:
            assert direct(n,edge)==v
    rows=[[*v,count] for v,count in sorted(hist.items())]
    digest=sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
    return {"n":n,"m":m,"all_min2":len(graphs),"labelled_min2":labelled,
            "connected_min2":len(graphs)-disconnected,"connected_labelled_min2":sum(label.values()),
            "profiles":len(hist),"profile_digest":digest,
            "front":[{"counts":v,"classes":hist[v],"labelled":label[v],
                      "representatives":[{"multiplicities":e,"petersen_contractions":witnesses.get(e)}
                                         for e in examples[v]]} for v in front]}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,choices=[8,9])
    parser.add_argument("counter",type=Path)
    arg=parser.parse_args()
    print(json.dumps(verify(arg.n,arg.counter.resolve()),indent=2))



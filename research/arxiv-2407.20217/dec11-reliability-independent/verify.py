"""Independent all-terminal reliability audit: vertex augmentation and partition inversion."""

from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial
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
    best = None
    ties = 0
    for order in candidate_orders(groups):
        code = tuple(a[order[i]][order[j]] for i,j in pairs(n))
        if best is None or code < best:
            best, ties = code, 1
        elif code == best:
            ties += 1
    return best, ties


def grow(n, parents, maximum, final):
    """Every graph has a highest-degree vertex; remove it to obtain a parent."""
    children = {}
    for parent in parents:
        base = matrix(n-1,parent)
        degrees = tuple(map(sum,base))
        spare = maximum-sum(parent)
        target = (spare,) if final else range(max(degrees),spare+1)
        for added in target:
            if added < max(degrees):
                continue
            for incident in compositions(added,n-1):
                if any(old+w > added for old,w in zip(degrees,incident)):
                    continue
                a = [row+[w] for row,w in zip(base,incident)] + [list(incident)+[0]]
                code, automorphisms = canon(a)
                children[code] = automorphisms
    return children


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


def partitions(n):
    """Restricted growth strings enumerate all set partitions exactly once."""
    def visit(prefix, largest):
        if len(prefix) == n:
            yield prefix
        else:
            for block in range(largest+2):
                yield from visit(prefix+(block,),max(largest,block))
    yield from visit((0,),0)


def partition_terms(n):
    terms = []
    for part in partitions(n):
        blocks = 1+max(part)
        sign = (-1)**(blocks-1)*factorial(blocks-1)
        inner = tuple(k for k,(i,j) in enumerate(pairs(n)) if part[i]==part[j])
        terms.append((sign,inner))
    return terms


def vector(edge,terms):
    """Möbius inversion on vertex partitions, then the size of edge subsets."""
    weights = [0]*12
    for mu,inside in terms:
        h = sum(edge[k] for k in inside)
        weights[h] += mu
    result = tuple(sum(c*comb(h,s) for h,c in enumerate(weights) if h>=s)
                   for s in range(12))
    assert result[:5] == (0,)*5 and result[-1] == 1
    return result[5:]


@cache
def all_labelled(n,m):
    slots = comb(n,2)
    return comb(slots+m-1,m) if slots else int(m==0)


@cache
def connected_labelled(n,m):
    # Split off the connected component of the distinguished vertex.
    return all_labelled(n,m) - sum(
        comb(n-1,k-1)*connected_labelled(k,j)*all_labelled(n-k,m-j)
        for k in range(1,n) for j in range(m+1))


def digest(hist):
    rows = [list(v)+[c] for v,c in sorted(hist.items())]
    return sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest(),rows


def petersen_witnesses(targets):
    # 0..4 form an outer pentagon; 5..9 form an inner pentagram. Contract
    # four edges of length zero and leave the other eleven at length one.
    edges = ([(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)]
             + [(5+i,5+(i+2)%5) for i in range(5)])
    witnesses = {}
    for zero in combinations(range(15),4):
        labels = list(range(10))
        for k in zero:
            u,v = edges[k]
            old,replace = labels[v],labels[u]
            labels = [replace if part==old else part for part in labels]
        components = sorted(set(labels))
        if len(components)!=6:
            continue
        a = [[0]*6 for _ in range(6)]
        for k,(u,v) in enumerate(edges):
            if k in zero:
                continue
            i,j = components.index(labels[u]),components.index(labels[v])
            if i==j:
                break
            a[i][j] += 1
            a[j][i] += 1
        else:
            code,_ = canon(a)
            if code in targets and code not in witnesses:
                witnesses[code] = [edges[k] for k in zero]
                if len(witnesses)==len(targets):
                    return witnesses
    raise AssertionError("A winning graph had no balanced Petersen contraction")


def verify():
    graphs = {():1}
    for n in range(2,7):
        graphs = grow(n,graphs,11,final=(n==6))
    assert sum(factorial(6)//aut for aut in graphs.values()) == all_labelled(6,11)
    terms = partition_terms(6)
    assert len(terms)==203
    hist, labelled, examples = Counter(),Counter(),{}
    for edges,aut in graphs.items():
        if not connected(matrix(6,edges)):
            continue
        v = vector(edges,terms)
        hist[v] += 1
        labelled[v] += factorial(6)//aut
        examples[v] = edges
    assert sum(labelled.values()) == connected_labelled(6,11)
    front = []
    for v in sorted(hist, reverse=True):
        if not any(all(a >= b for a,b in zip(u,v)) for u in front):
            front.append(v)
    assert len(front)==2
    for v in front:
        assert hist[v]==1
    small, large = front
    # R_small - R_large = p^5 (1-p)^4 (1-4p+2p²).
    assert tuple(a-b for a,b in zip(small,large)) == (1,-2,-1,0,0,0,0)
    witnesses = petersen_witnesses({examples[v] for v in front})
    report = {"all_unlabelled":len(graphs), "connected_unlabelled":sum(hist.values()),
              "all_labelled":all_labelled(6,11), "connected_labelled":sum(labelled.values()),
              "distinct_vectors":len(hist), "unlabelled_histogram_sha256":digest(hist)[0],
              "labelled_histogram_sha256":digest(labelled)[0],
              "front":[{"vector":list(v),"multiplicities":examples[v],
                        "petersen_contractions":witnesses[examples[v]],
                        "labelled":labelled[v],"unlabelled":hist[v]} for v in front]}
    return report,hist,labelled


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--histograms",help="optionally save both exact sorted coefficient histograms")
    args = p.parse_args()
    report,hist,labelled = verify()
    if args.histograms:
        with open(args.histograms,"w",encoding="utf-8") as f:
            json.dump({"unlabelled":digest(hist)[1],"labelled":digest(labelled)[1]},f,separators=(",",":"))
    print(json.dumps(report,indent=2))

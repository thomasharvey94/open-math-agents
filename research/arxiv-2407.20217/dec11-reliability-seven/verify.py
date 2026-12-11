"""Seven-terminal, twelve-link classification by vertex augmentation and two exact coefficient counts."""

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
    # three edges of length zero and leave the other twelve at length one.
    edges = ([(i,(i+1)%5) for i in range(5)] + [(i,i+5) for i in range(5)]
             + [(5+i,5+(i+2)%5) for i in range(5)])
    witnesses = {}
    for zero in combinations(range(15),3):
        labels = list(range(10))
        for k in zero:
            u,v = edges[k]
            old,replace = labels[v],labels[u]
            labels = [replace if part==old else part for part in labels]
        components = sorted(set(labels))
        if len(components)!=7:
            continue
        a = [[0]*7 for _ in range(7)]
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


# Subset masks for each induced vertex set, and each proper component
# containing its least numbered vertex. Remainders have smaller masks.
def subset_terms():
    inside, splits = [[] for _ in range(128)], [[] for _ in range(128)]
    for s in range(1,128):
        inside[s] = [k for k,(u,v) in enumerate(pairs(7)) if (s>>u)&(s>>v)&1]
        anchor = s & -s
        rem = (s-1)&s
        while rem:
            if rem & anchor:
                splits[s].append((rem, s^rem))
            rem = (rem-1)&s
    return inside,splits


def connected_polynomial(edges,inside,splits):
    # The generating polynomial is evaluated at B. All coefficients count
    # physical edge sets and hence are at most C(12,6)=924<B: its base-B
    # digits are the exact coefficients. No multiplication or subtraction
    # is performed modulo B.
    b = 1024
    powers = [(1+b)**i for i in range(13)]
    poly_all = [powers[sum(edges[k] for k in e)] for e in inside]
    con = [0]*128
    for s in range(1,128):
        con[s] = poly_all[s]-sum(con[u]*poly_all[v] for u,v in splits[s])
    x = con[-1]
    coeff = []
    for _ in range(13):
        x,d = divmod(x,b)
        coeff.append(d)
    assert x==0 and coeff[:6]==[0]*6 and coeff[-1]==1
    return tuple(coeff[6:])


def mobius_vector(edges,terms):
    weights = [0]*13
    for mu,inside in terms:
        weights[sum(edges[k] for k in inside)] += mu
    coeff = tuple(sum(c*comb(h,s) for h,c in enumerate(weights) if h>=s) for s in range(13))
    assert coeff[:6]==(0,)*6 and coeff[-1]==1
    return coeff[6:]


def verify():
    g = {():1}
    for n in range(2,8):
        g = grow(n,g,12,n==7)
    assert sum(factorial(7)//aut for aut in g.values())==all_labelled(7,12)
    inside,splits = subset_terms()
    terms = partition_terms(7)
    assert len(terms)==877
    hist, label, example = Counter(),Counter(),{}
    for edges,aut in g.items():
        if connected(matrix(7,edges)):
            v = mobius_vector(edges,terms)
            assert v==connected_polynomial(edges,inside,splits)
            hist[v] += 1
            label[v] += factorial(7)//aut
            example[v] = edges
    assert sum(label.values())==connected_labelled(7,12)
    front = []
    for v in sorted(hist,reverse=True):
        if not any(all(i>=j for i,j in zip(u,v)) for u in front):
            front.append(v)
    winner = (432,612,456,216,66,12,1)
    complete_bipartite = [[int((i<3)!=(j<3)) for j in range(7)] for i in range(7)]
    assert front==[winner] and hist[winner]==1 and example[winner]==canon(complete_bipartite)[0]
    witnesses = petersen_witnesses({example[v] for v in front})
    return {"all_unlabelled":len(g),"all_labelled":all_labelled(7,12),
            "connected_unlabelled":sum(hist.values()),"connected_labelled":sum(label.values()),
            "distinct_vectors":len(hist),"unlabelled_digest":digest(hist)[0],"labelled_digest":digest(label)[0],
            "front":[{"vector":v,"multiplicities":example[v],"unlabelled":hist[v],"labelled":label[v],
                      "petersen_contractions":witnesses[example[v]]} for v in front]},hist,label


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--histograms",help="optional path for both coefficient histograms")
    args = parser.parse_args()
    report,hist,label = verify()
    if args.histograms:
        with open(args.histograms,"w",encoding="utf-8") as f:
            json.dump({"unlabelled":digest(hist)[1],"labelled":digest(label)[1]},f,separators=(",",":"))
    print(json.dumps(report,indent=2))



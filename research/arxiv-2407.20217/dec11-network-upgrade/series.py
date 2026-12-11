"""All-terminal reliability of finite subdivisions, using exact rational probabilities."""
from fractions import Fraction as F
from math import prod
from design import probability, read_profiles


def chain(links):
    if not links or any(not 0 < h < 1 for h in links):
        raise ValueError("Each chain needs at least one link, with 0 < survival < 1")
    intact, one_break = F(1), F(0)
    for h in links:
        intact, one_break = h*intact, (1-h)*intact+h*one_break
    admissible = intact+one_break
    effective = intact/admissible
    assert effective == 1/(1+sum((1-h)/h for h in links))
    return admissible, effective


def expanded_edges(vertices, chains):
    edges = []
    for a,b,links in chains:
        path = [a,*range(vertices,vertices+len(links)-1),b]
        vertices += len(links)-1
        edges.extend(zip(path,path[1:],links))
    return vertices,edges


def connected(vertices, edges):
    parent = list(range(vertices))
    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u
    for a,b in edges:
        parent[root(a)] = root(b)
    return len({root(i) for i in range(vertices)})==1


def direct(vertices, chains):
    vertices, edges = expanded_edges(vertices,chains)
    # Use integer numerators with a single common denominator for faster exact enumeration.
    common = prod(h.denominator for _,_,h in edges)
    res = 0
    for mask in range(1<<len(edges)):
        live = [(a,b) for i,(a,b,h) in enumerate(edges) if mask>>i&1]
        if connected(vertices,live):
            res += prod(h.numerator if mask>>i&1 else h.denominator-h.numerator
                        for i,(_,_,h) in enumerate(edges))
    return F(res,common)


def reduced(vertices,chains):
    network = [(a,b,*chain(links)) for a,b,links in chains]
    admissible = prod(g for _,_,g,_ in network)
    total = F(0)
    for mask in range(1<<len(chains)):
        live = [(a,b) for i,(a,b,_,_) in enumerate(network) if mask>>i&1]
        if connected(vertices,live):
            total += prod(p if mask>>i&1 else 1-p for i,(_,_,_,p) in enumerate(network))
    return admissible*total


def example(h,L):
    profiles = read_profiles()
    g,p = chain([h]*L)
    j,q = chain([h]*(2*L))
    factor = g**10*j
    expanded = [factor*probability(r,p,q) for r in profiles]
    endpoints = [probability(r,h**L,h**(2*L)) for r in profiles]
    best = [i for i,v in enumerate(expanded,1) if v==max(expanded)]
    ends = [i for i,v in enumerate(endpoints,1) if v==max(endpoints)]
    return best,ends,max(expanded),expanded,p,q,factor


def check():
    examples = [
        (3,[(0,1,[F(2,3)]),(1,2,[F(2,5),F(5,7)]),(2,0,[F(7,8),F(2,3),F(3,4)])]),
        (3,[(0,1,[F(4,5)]),(0,1,[F(2,7),F(5,6)]),(1,2,[F(9,10),F(2,3)])]),
        (3,[(0,1,[F(4,7),F(8,9)])]),
    ]
    for vertices,chains in examples:
        assert reduced(vertices,chains)==direct(vertices,chains)
    profiles = read_profiles()
    h=F(7,9)
    alpha,p=chain([h])
    beta,q=chain([h,h])
    for r in profiles:
        chains=[(a,b,[h]) for (a,b),n in r['ordinary'] for _ in range(n)]
        chains.append((*r['special'],[h,h]))
        assert direct(6,chains) == alpha**10*beta*probability(r,p,q)
    for L in range(1,13):
        switch = F(2*L,1+2*L)
        for h in (switch/2,switch,(1+switch)/2):
            winners,*_ = example(h,L)
            assert winners == ([5] if h<switch else [1,5] if h==switch else [1])
    print("Exact expanded-graph subset enumeration on 3 varied networks and all 8 profiles; 36 doubled-route switches checked.")
    for h in (F(22,25),F(8,9),F(9,10)):
        best,ends,value,values,p,q,factor=example(h,4)
        print(f"h={h}: p={p}, q={q}, all-terminal winners {best}, endpoints-only {ends}; "
              f"all-terminal reliability {float(value):.9%}; all chains admissible {float(factor):.9%}")
        if h==F(9,10):
            assert ends==[5] and best==[1]
            print(f"At h=0.9, choosing profile 5 for the all-terminal requirement costs "
                  f"{float((values[0]-values[4])*100):.9f} percentage points.")


if __name__=="__main__":
    check()

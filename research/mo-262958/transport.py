"""Certified destination aggregation for balanced transportation with integer inputs."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


@dataclass
class TransportResult:
    lower: F
    upper: F
    groups: list
    group_shipments: np.ndarray
    row_prices: list
    history: list

    def shipments(self, demand):
        """Yield (source, destination, exact mass) for positive physical shipments."""
        for b, group in enumerate(self.groups):
            mass = sum(int(demand[j]) for j in group)
            for i in np.flatnonzero(self.group_shipments[:,b]):
                rate = F(int(self.group_shipments[i,b]), mass)
                for j in group:
                    yield int(i), int(j), rate*int(demand[j])


def _integer_array(a, name):
    arr = np.asarray(a)
    if arr.dtype.kind not in "iu" or (arr.dtype.kind == "u" and arr.size and arr.max() >= 2**63):
        raise ValueError(f"{name} must contain signed 64-bit integers")
    return arr.astype(np.int64, copy=False)


def _lp(c, supply, demand):
    rows, cols = c.shape
    variables = np.arange(rows*cols)
    indices = np.concatenate([variables//cols, rows+variables%cols])
    columns = np.tile(variables, 2)
    eq = coo_matrix((np.ones(2*len(variables)), (indices,columns)),
                    shape=(rows+cols,len(variables))).tocsc()
    return linprog(c.reshape(-1), A_eq=eq, b_eq=np.r_[supply,demand],
                   method="highs-ds", bounds=(0,None))


def _exact_transport(weighted, supply, sizes):
    # Used when a floating-point basic solution cannot be certified.
    import networkx as nx
    m, g = weighted.shape
    common = lcm(*map(int,sizes))
    graph = nx.DiGraph()
    for i in range(m):
        graph.add_node(i, demand=-int(supply[i]))
    for b in range(g):
        graph.add_node(m+b, demand=int(sizes[b]))
        for i in range(m):
            graph.add_edge(i,m+b,weight=int(weighted[i,b])*(common//int(sizes[b])))
    _, flow = nx.network_simplex(graph)
    return np.array([[flow[i][m+b] for b in range(g)] for i in range(m)], dtype=np.int64)


def _prices(weighted, sizes, z):
    """Recover exact row prices from complementarity on a proposed optimal support."""
    m, g = z.shape
    edges = {}
    def constrain(i,j,c):
        if i != j and (i,j) in edges:
            edges[i,j] = min(edges[i,j],c)
        elif i != j:
            edges[i,j] = c
    for b in range(g):
        active = np.flatnonzero(z[:,b])
        i = int(active[0])
        size, offset = int(sizes[b]), int(weighted[i,b])
        for j in range(m):
            constrain(i,j,F(int(weighted[j,b])-offset,size))
        for j in active[1:]:
            constrain(int(j),i,F(offset-int(weighted[j,b]),size))
    prices = [F(0)]*m
    for _ in range(m):
        changed = False
        for (i,j),difference in edges.items():
            new = prices[i]+difference
            if new < prices[j]:
                prices[j] = new
                changed = True
        if not changed:
            return prices
    raise ArithmeticError("proposed support has a negative reduced-cost cycle")


def _feasible(z,supply,sizes):
    return (np.all(z >= 0) and np.array_equal(z.sum(axis=1),supply)
            and np.array_equal(z.sum(axis=0),sizes))


def _reduced(weighted,supply,sizes):
    if sum(map(int,sizes)) < 2**52:
        lp = _lp(np.asarray(weighted,dtype=float)/sizes,supply,sizes)
        if lp.success:
            z = np.rint(lp.x).astype(np.int64).reshape(weighted.shape)
            if _feasible(z,supply,sizes):
                try:
                    return z,_prices(weighted,sizes,z)
                except ArithmeticError:
                    pass
    z = _exact_transport(weighted,supply,sizes)
    if not _feasible(z,supply,sizes):
        raise ArithmeticError("invalid exact reduced solution")
    return z,_prices(weighted,sizes,z)


def _winners(c, prices):
    # Integer costs permit exact fraction comparisons using only their floors
    # plus the ordering of the fractional parts. Ties choose a fixed source.
    whole = [p.__floor__() for p in prices]
    order = sorted(range(len(prices)), key=lambda i: (whole[i]-prices[i],i))
    span = max(map(abs,whole))+max(abs(int(c.min())),abs(int(c.max())))
    dtype = object if span >= 2**63 else np.int64
    values = c[order].astype(dtype,copy=False)-np.array([whole[i] for i in order],dtype=dtype)[:,None]
    return np.asarray(order,dtype=np.int64)[values.argmin(axis=0)]


def aggregation_bound(cost,supply,demand,groups,source_adjustment=None):
    """Exact a priori upper bound on aggregation regret, in input cost units."""
    c,s,d = (_integer_array(x,name) for x,name in
             ((cost,"cost"),(supply,"supply"),(demand,"demand")))
    if c.ndim!=2 or s.ndim!=1 or d.ndim!=1 or c.shape!=(len(s),len(d)) or len(groups)!=len(d):
        raise ValueError("incompatible transportation dimensions")
    if np.any(s<0) or np.any(d<0) or sum(map(int,s))!=sum(map(int,d)):
        raise ValueError("nonnegative marginals must balance")
    a = [F(0)]*len(s) if source_adjustment is None else list(map(F,source_adjustment))
    if len(a)!=len(s):
        raise ValueError("one adjustment per source is required")
    by_label = {}
    for j,label in enumerate(groups):
        if d[j]:
            by_label.setdefault(label,[]).append(j)
    correction = sum((int(z)*price for z,price in zip(s,a)),F(0))
    for entries in by_label.values():
        size = sum(int(d[j]) for j in entries)
        mean = [F(sum(int(c[i,j])*int(d[j]) for j in entries),size)-a[i] for i in range(len(s))]
        correction += sum(int(d[j])*max(base-int(c[i,j]) for i,base in enumerate(mean))
                          for j in entries)
    return correction


def solve(cost,supply,demand,groups=None,*,tolerance=0):
    """Certify lower <= full optimum <= upper and refine until gap <= tolerance.

    Cost shape is (number of sources, number of destinations). Marginals and
    tariffs are integers in a chosen common unit. Repeated group labels group
    destinations. Zero-demand sites may be omitted from the result's groups.
    """
    c, s, d = (_integer_array(x,n) for x,n in
               [(cost,"cost"),(supply,"supply"),(demand,"demand")])
    if c.ndim!=2 or s.ndim!=1 or d.ndim!=1 or c.shape!=(len(s),len(d)):
        raise ValueError("matrix shape does not match supply and demand lengths")
    amount = sum(map(int,d))
    if np.any(s<0) or np.any(d<0) or sum(map(int,s))!=amount or amount>=2**63:
        raise ValueError("nonnegative marginals must balance with total below 2^63")
    tolerance = F(tolerance)
    if tolerance < 0:
        raise ValueError("tolerance must be nonnegative")
    if groups is None:
        groups = [0]*len(d)
    if len(groups)!=len(d):
        raise ValueError("one cluster label per destination is required")
    by_label = {}
    for j,label in enumerate(groups):
        if d[j]:
            by_label.setdefault(label,[]).append(j)
    blocks = [np.asarray(js,dtype=np.int64) for js in by_label.values()]
    if not amount:
        return TransportResult(F(0),F(0),[],np.zeros((len(s),0),dtype=np.int64),[F(0)]*len(s),[])
    max_cost = max(abs(int(c.min())),abs(int(c.max())))
    arithmetic = c.astype(object) if amount*max_cost>=2**63 else c
    history = []
    while True:
        sizes = np.asarray([sum(map(int,d[b])) for b in blocks],dtype=np.int64)
        weighted = np.column_stack([arithmetic[:,b] @ d[b] for b in blocks])
        z,prices = _reduced(weighted,s,sizes)
        upper = sum(F(sum(int(z[i,b])*int(weighted[i,b]) for i in np.flatnonzero(z[:,b])),
                      int(sizes[b])) for b in range(len(blocks)))
        reduced_lower = sum(int(v)*u for v,u in zip(s,prices))
        reduced_lower += sum(int(sizes[b])*min(F(int(weighted[i,b]),int(sizes[b]))-prices[i]
                                                for i in range(len(s))) for b in range(len(blocks)))
        if reduced_lower != upper:
            raise ArithmeticError("reduced primal and dual certificates disagree")
        winners = _winners(c,prices)
        dual_mass = np.zeros(len(s),dtype=np.int64)
        np.add.at(dual_mass,winners,d)
        lower = sum(int(int(a)-int(b))*v for a,b,v in zip(s,dual_mass,prices))
        lower += sum(int(co)*int(dj) for co,dj in zip(c[winners,np.arange(len(d))],d))
        if lower>upper:
            raise ArithmeticError("inconsistent full-network primal and dual certificates")
        history.append({"groups":len(blocks),"reduced_arcs":len(s)*len(blocks),
                        "lower":lower,"upper":upper})
        if upper-lower<=tolerance:
            return TransportResult(lower,upper,blocks,z,prices,history)
        children = [b[winners[b]==i] for b in blocks for i in np.unique(winners[b])]
        if len(children)<=len(blocks):
            raise ArithmeticError("a positive exact gap must split a destination group")
        blocks = children

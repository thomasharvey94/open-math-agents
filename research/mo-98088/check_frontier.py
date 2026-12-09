"""Recheck junction-budget bounds from set partitions, without an optimizer."""
from functools import cache
from itertools import product
import json
from pathlib import Path

from check import certify,require
from existing_sites import best_existing
from geometry import bounds


@cache
def partitions(mask):
    """All unordered partitions of the labelled bits, as tuples of masks."""
    if not mask: return ((),)
    first=mask & -mask
    output=[]
    for blocks in partitions(mask ^ first):
        output.append((first,)+blocks)
        for i in range(len(blocks)):
            output.append(blocks[:i]+(blocks[i]|first,)+blocks[i+1:])
    return tuple(output)


@cache
def subtrees(mask):
    """Split families of a subtree, whose root is one label or an unlabelled junction."""
    options=[]
    for i in range(mask.bit_length()):
        bit=1<<i
        if mask&bit:
            options.extend(partitions(mask^bit))
    options.extend(p for p in partitions(mask) if len(p)>=2)
    families=set()
    for parts in options:
        for branches in product(*(subtrees(m) for m in parts)):
            families.add(frozenset((mask,)).union(*branches))
    return tuple(families)


def all_shapes(n):
    root_labels=(1<<(n-1))-1
    shapes=set()
    for parts in partitions(root_labels):
        for branches in product(*(subtrees(m) for m in parts)):
            shapes.add(frozenset().union(*branches))
    return shapes


def signature(tree,n):
    adj={}
    for i,j in tree:
        require(type(i) is int and type(j) is int and i!=j,"bad edge")
        require(j not in adj.get(i,set()),"duplicate edge")
        adj.setdefault(i,set()).add(j); adj.setdefault(j,set()).add(i)
    require(set(adj)==set(range(len(adj))) and len(adj)>=n and len(tree)==len(adj)-1,"bad tree")
    require(all(len(adj[j])>=3 for j in range(n,len(adj))),"unnecessary junction")
    seen=set()
    output=set()
    def visit(i,prev):
        require(i not in seen,"cycle")
        seen.add(i)
        labels=(1<<i) if i<n else 0
        for j in adj[i]-{prev}:
            child=visit(j,i)
            output.add(child)
            labels|=child
        return labels
    require(visit(n-1,-1)==(1<<n)-1 and seen==set(adj),"unconnected tree")
    return frozenset(output)


def check_frontier(data,extras):
    terminals=data["terminals"]; n=len(terminals)
    full=certify(data)
    families=all_shapes(n)
    full_signatures=[(frozenset(s),lo) for lo,_,s in full]
    all_full={s for s in families if len(s)==2*n-3}
    require(all_full=={s for s,_ in full_signatures},"full topology mismatch")
    base_lo,base_hi,_=best_existing(terminals)
    result=[(base_lo,base_hi)]
    for k in range(1,n-2):
        lower,upper=result[-1]
        witnessed={}
        for tree in extras[str(k)]:
            s=signature(tree["tree"],n)
            require(s in families and len(s)==n+k-1 and s not in witnessed,"unexpected topology")
            witnessed[s],up=bounds(terminals,tree)
            upper=min(upper,up)
        for s in families:
            if len(s)!=n+k-1: continue
            restrictions=[lo for f,lo in full_signatures if s<=f]
            require(bool(restrictions),"no binary refinement")
            low=max(restrictions)
            if s in witnessed: low=max(low,witnessed[s])
            lower=min(lower,low)
        result.append((lower,upper))
    result.append((min(r[0] for r in full),min(result[-1][1],min(r[1] for r in full))))
    return result


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    d=json.loads((here/"oregon-certificate.json").read_text())
    extras=json.loads((here/"junction-witnesses.json").read_text())
    results=check_frontier(d,extras)
    for k,(l,u) in enumerate(results):
        print(k,"additional junctions allowed:",float(l),float(u),"normalized metres")
    for fee in (100,250,580,800):
        low=[l+k*fee for k,(l,_) in enumerate(results)]
        high=[u+k*fee for k,(_,u) in enumerate(results)]
        best=min(range(len(high)),key=high.__getitem__)
        require(all(k==best or low[k]>high[best] for k in range(len(low))),"fee not decisive")
        print(fee,"normalized metres per junction: choose",best)

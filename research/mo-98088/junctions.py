"""Enumerate all terminal-labelled contracted topologies for junction-budget comparisons."""
import json
from pathlib import Path

from geometry import branches,bounds
from road import fit,topologies
import numpy as np


def key(tree,n):
    return tuple(sorted(s for _,_,s in branches(tree,n)))


def contractions(tree,n):
    """Collapse one edge touching an unlabelled branch vertex, retaining any terminal."""
    for ei,(a,b) in enumerate(tree):
        keep,drop=sorted((a,b))
        if drop<n: continue
        def replace(x):
            return (keep if x==drop else x-int(x>drop))
        yield tuple((replace(i),replace(j)) for jx,(i,j) in enumerate(tree) if jx!=ei)


def families(n):
    """The refinements bitset records every full labelled topology which contracts to this one."""
    full=topologies(n)
    levels=[{} for _ in range(n-1)]
    levels[-1]={key(tree,n):(tree,1<<i) for i,tree in enumerate(full)}
    for k in range(n-2,0,-1):
        for tree,refs in levels[k].values():
            for reduced in contractions(tree,n):
                signature=key(reduced,n)
                prior=levels[k-1].get(signature)
                levels[k-1][signature]=(reduced,refs|(prior[1] if prior else 0))
    return levels


def fixed_lower(refs,full_lowers):
    return max(l for i,l in enumerate(full_lowers) if refs>>i&1)


def frontier(data):
    from check import certify
    from existing_sites import best_existing
    terminals=data["terminals"]; n=len(terminals)
    full=certify(data)
    oldlo,oldup,oldtree=best_existing(terminals)
    witnesses={}
    levels=families(n)
    best_up=oldup
    print("Junctions, covered topologies, new solves, certified cost range (m)",flush=True)
    print(0,len(levels[0]),0,float(oldlo),float(oldup),flush=True)
    for k in range(1,n-2):
        ordered=sorted(((fixed_lower(refs,[f[0] for f in full]),signature,tree)
                        for signature,(tree,refs) in levels[k].items()),key=lambda v:v[0])
        covered=[]
        best_lower=min(best_up,oldlo)
        for lower,signature,tree in ordered:
            if lower>=best_up:
                best_lower=min(best_lower,lower)
                break
            proposed=fit(np.array([t["location"] for t in terminals]),
                         [t["population"] for t in terminals],tree)
            l,u=bounds(terminals,proposed)
            best_lower=min(best_lower,max(l,lower))
            best_up=min(best_up,u)
            covered.append(proposed)
        witnesses[str(k)]=covered
        oldlo=best_lower
        print(k,len(ordered),len(covered),float(best_lower),float(best_up),flush=True)
    print(n-2,len(full),0,float(min(f[0] for f in full)),float(min(f[1] for f in full)),flush=True)
    return witnesses


if __name__=="__main__":
    base=Path(__file__).resolve().parent
    data=json.loads((base/"oregon-certificate.json").read_text())
    result=frontier(data)
    (base/"junction-witnesses.json").write_text(json.dumps(result,separators=(",",":"))+"\n")

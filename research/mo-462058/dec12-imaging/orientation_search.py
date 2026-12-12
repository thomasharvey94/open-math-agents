"""Uniform orientation search conditional on equality of all folded counts.

The five labels are 0, +/-1 (same singleton in A and B), and +/-2 (flipped).
Their signs identify the side used in A. A zero means no singleton at this
reflection orbit. Both empty and double orbits cancel from every second
moment difference. No image support condition outside the radius is used.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from orientations import interaction, measure, swap


def example(sites, digits):
    a,b=[],[]
    for point,d in zip(sites,digits):
        if d:
            a.append(point if d>0 else swap(point))
            b.append(a[-1] if abs(d)==1 else swap(a[-1]))
    return a,b


def scan(radius,stop,on_prefix=None):
    sites=[(n-i,i) for n in range(1,stop+1) for i in range((n+1)//2)]
    layers=[0]+[sum(sum(u)<=d for u in sites) for d in range(1,stop+1)]
    weights=[[interaction(u,v,stop) for v in sites[:i]] for i,u in enumerate(sites)]
    passed=Counter()
    visited=Counter()
    last={}
    def visit(i,signs,has1,has2,loss):
        n=sum(sites[i])
        visited[n]+=1
        one=[0]*(stop+1)
        two=[0]*(stop+1)
        for j,z in enumerate(signs):
            if not z:
                continue
            row=two if abs(z)==1 else one
            w=weights[i][j]
            sg=1 if z>0 else -1
            for k in range(n,stop+1):
                row[k]+=sg*w[k]
        # The two singleton families may be exchanged, and each family
        # may be negated independently. These only change the overall sign
        # of the difference, so normalize their first occurrences.
        choices=[0,1]
        if has1:
            choices += [-1,2]
        if has2:
            choices += [-2]
        for d in choices:
            row=one if abs(d)==1 else two
            scale=(d>0)-(d<0)
            # No two different points of the current shell interact until later.
            if i+1==layers[n] and loss[n]+scale*row[n]:
                continue
            x,y=has1 or abs(d)==1, has2 or abs(d)==2
            if i+1==layers[n] and n>=radius and not (x and y):
                continue
            diff=loss.copy()
            if scale:
                for k in range(n,stop+1):
                    diff[k]+=scale*row[k]
            new=signs+(d,)
            if i+1==layers[n]:
                passed[n]+=1
                if n>=radius and on_prefix is not None:
                    on_prefix(n,sites[:len(new)],new)
                if n>=radius and n not in last:
                    a,b=example(sites,new)
                    assert measure(a,n)==measure(b,n)
                    last[n]=dict(a=a,b=b)
            if i+1<len(sites):
                visit(i+1,new,x,y,diff)
    visit(0,(),False,False,[0]*(stop+1))
    return dict(radius=radius,last_length=2*stop,
                prefixes={n:passed[n] for n in range(radius,stop+1)},
                nodes=sum(visited.values()),examples=last)


def check():
    from itertools import product
    for stop in range(2,5):
        sites=[(n-i,i) for n in range(1,stop+1) for i in range((n+1)//2)]
        weights={(i,j):interaction(sites[i],sites[j],stop) for i,j in combinations(range(len(sites)),2)}
        counts=Counter()
        for signs in product((0,1,-1,2,-2),repeat=len(sites)):
            if 1 not in map(abs,signs) or 2 not in map(abs,signs):
                continue
            x,y=example(sites,signs)
            a,b=measure(x,stop),measure(y,stop)
            assert a["totals"]==b["totals"]
            diff=[p-q for p,q in zip(a["squares"],b["squares"])]
            reconstruction=[0]*(stop+1)
            for (i,j),w in weights.items():
                z=signs[i]*signs[j]
                if abs(z)==2:
                    for k,value in enumerate(w):
                        reconstruction[k]+=value*z//2
            assert diff==reconstruction
            if not any(diff):
                for r in range(2,stop+1):
                    labels={abs(d) for u,d in zip(sites,signs) if sum(u)<=r}
                    if {1,2}<=labels:
                        counts[r]+=1
        for r in range(2,stop+1):
            # The normalization acts freely when both families are present.
            assert scan(r,stop)["prefixes"][stop]*8==counts[r]
    print("Direct moments, normalized counts and pair expansions through radius four passed.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--radius",type=int,default=4)
    p.add_argument("--through",type=int,default=14,help="Maximum even walk length")
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.check:
        check()
    else:
        if a.through%2 or not 2<=a.radius<=a.through//2<=16:
            p.error("Choose 2 <= radius <= even length/2 <= 16")
        print(json.dumps(scan(a.radius,a.through//2),indent=2))

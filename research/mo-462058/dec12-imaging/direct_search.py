"""Independent uniform histogram test by extending complete image pairs.

No folding condition, moment formula or signed pair pruning is used. At every
step keep the pairs whose exact histograms agree. Identify each image under
whole-image reflection and each pair under exchange of the images.
"""
import argparse
from collections import defaultdict

import json
from random import Random
from readout import histogram

def start(n):
    return n*(n+1)//2

def reverse(value,n):
    return int(f"{value:0{n+1}b}"[::-1],2)

def image(mask,n):
    return {(i,d-i) for d in range(n+1) for i in range(d+1) if mask>>(start(d)+i)&1}

def reflect(mask,n):
    return sum(reverse(mask>>start(k)&((1<<(k+1))-1),k)<<start(k) for k in range(n+1))

def extensions(mask,n):
    """All histogram keys after extending the mask on diagonal n.

    Paths which touch the new shell do so just once, at the midpoint.
    All other paths give a shared histogram. For each new visible pixel the
    midpoint contribution is simply shifted by one bin when it is marked.
    Use a carry-free integer base to encode whole histograms.
    """
    # There are at most 4^(2n) walks, so 4n+1 bits per bin suffice.
    width=4*n+1
    B=1<<width
    fronts={(0,0):1}
    for _ in range(n):
        step=defaultdict(int)
        for (x,y),poly in fronts.items():
            if mask>>(start(x+y)+x)&1:
                poly*=B
            step[x+1,y]+=poly
            step[x,y+1]+=poly
            if x:
                step[x-1,y]+=poly
            if y:
                step[x,y-1]+=poly
        fronts=step
    base=0
    changes=[0]*(n+1)
    for (x,y),poly in fronts.items():
        square=poly*poly
        if x+y==n:
            changes[x]=square*(B-1)
        elif mask>>(start(x+y)+x)&1:
            square*=B
        base+=square
    options=[base]
    for delta in changes:
        options.extend([x+delta for x in options])
    return options

def search(radius,last):
    # Each pair stores two lower masks and their two reflections.
    pairs={(0,0,0,0)}
    history=[]
    for n in range(last+1):
        fresh=set()
        rev=[reverse(i,n)<<start(n) for i in range(1<<(n+1))]
        for a,ar,b,br in pairs:
            groups=defaultdict(list)
            for i,h in enumerate(extensions(a,n)):
                x=a+(i<<start(n))
                y=ar+rev[i]
                if x>y and a==ar:
                    continue
                groups[h].append((min(x,y),max(x,y)))
            for i,h in enumerate(extensions(b,n)):
                if h not in groups:
                    continue
                u=b+(i<<start(n))
                v=br+rev[i]
                if u>v and b==br:
                    continue
                small,large=min(u,v),max(u,v)
                for x,y in groups[h]:
                    # At n=radius the canonical masks coincide exactly
                    # when the required agreement up to reflection holds.
                    if n>=radius and x==small:
                        continue
                    if x<=small:
                        fresh.add((x,y,small,large))
                    else:
                        fresh.add((small,large,x,y))
        pairs=fresh
        entry=dict(half=n,survivors=len(pairs))
        if n>=radius and pairs:
            a,ar,b,br=min(pairs)
            first,second=image(a,n),image(b,n)
            assert all(histogram(first,k)==histogram(second,k) for k in range(n+1))
            keep=(1<<start(radius+1))-1
            assert a&keep!=b&keep and a&keep!=br&keep
            entry.update(a=sorted(first),b=sorted(second))
        history.append(entry)
        if not pairs:
            break
    return dict(radius=radius,through=2*history[-1]["half"],history=history)


def check():
    rng=Random(462058)
    tests=0
    for n in range(8):
        for _ in range(6):
            mask=rng.getrandbits(start(n))
            for d,packed in enumerate(extensions(mask,n)):
                full=mask+(d<<start(n))
                p=image(full,n)
                assert image(reflect(full,n),n)=={(y,x) for x,y in p}
                counts=histogram(p,n)
                assert packed==sum(nwalk<<((4*n+1)*k) for k,nwalk in counts.items())
                tests+=1
    print(tests,"packed histograms and reflections matched independent counts.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--radius",type=int,default=4)
    p.add_argument("--half",type=int,default=7)
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.check:
        check()
    elif not 1<=a.radius<=5 or not a.radius<=a.half<=12:
        p.error("Choose a radius up to five and a half-length between the radius and twelve.")
    else:
        print(json.dumps(search(a.radius,a.half),indent=2))

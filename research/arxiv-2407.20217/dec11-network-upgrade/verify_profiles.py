"""Check every conditional signature using vertex augmentation and survivor subsets."""
from collections import Counter
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import sys

from profiles import nondominated, signatures
from upgrade import PAIRS

other=Path(__file__).resolve().parent.parent/"dec11-reliability-independent"
sys.path.insert(0,str(other))
from verify import grow


def audit():
    graphs={():1}
    for n in range(2,7):
        graphs=grow(n,graphs,10,n==6)
    assert sum(factorial(6)//a for a in graphs.values())==comb(24,10)
    encountered=set()
    sizes=[0]*1024
    for i in range(1,len(sizes)):
        sizes[i]=sizes[i//2]+i%2
    for code in graphs:
        edges=[e for e,c in zip(PAIRS,code) for _ in range(c)]
        # A partition is stored as the component identifier of each terminal.
        labels=[tuple(range(6))]*1024
        connected=[0]*11
        bipartitions=Counter()
        for mask in range(1,1024):
            bit=mask&-mask
            u,v=edges[bit.bit_length()-1]
            part=labels[mask-bit]
            a,b=part[u],part[v]
            labels[mask]=part if a==b else tuple(a if i==b else i for i in part)
            comp=set(labels[mask])
            k=sizes[mask]
            if len(comp)==1:
                connected[k]+=1
            elif len(comp)==2:
                cut=sum(1<<i for i,c in enumerate(labels[mask]) if c==labels[mask][0])
                bipartitions[k,cut]+=1
        for u,v in PAIRS:
            forced=connected.copy()
            for (k,cut),count in bipartitions.items():
                if ((cut>>u)^(cut>>v))&1:
                    forced[k]+=count
            encountered.add(tuple(connected+forced))
    primary=signatures()
    assert encountered==set(primary)
    assert len(nondominated(primary))==8
    blob="\n".join(",".join(map(str,s)) for s in sorted(encountered)).encode()
    print(len(graphs),"ordinary isomorphism classes;",len(encountered),"verified signatures")
    print("signature SHA-256",sha256(blob).hexdigest())


if __name__=="__main__":
    audit()

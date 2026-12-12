"""Complete histogram search after the signed second-moment pruning test."""
from itertools import product
from functools import lru_cache
import argparse
import json
from orientation_search import scan, example, swap
from readout import histogram


@lru_cache(maxsize=30000)
def counts(marked,n):
    return histogram(marked,n)


def complete(radius,stop):
    assert 2<=radius<=stop<=13

    found={}
    tested={}
    def on_prefix(n,sites,signs):

        if n in found:
            return
        a,b=example(sites,signs)
        symmetric=[p for p,s in zip(sites,signs) if not s]
        symmetric.extend((i,i) for i in range(n//2+1))
        # Either all or neither pixels of a neutral orbit are present.
        for flags in product((0,1),repeat=len(symmetric)):

            common={x for u,both in zip(symmetric,flags) if both for x in (u,swap(u))}
            A,B=common|set(a),common|set(b)
            tested[n]=tested.get(n,0)+1
            for k in range(1,n+1):
                x=frozenset(p for p in A if sum(p)<=k)
                y=frozenset(p for p in B if sum(p)<=k)
                if counts(x,k)!=counts(y,k):
                    break
            else:
                found[n]=dict(a=sorted(A),b=sorted(B))
                return
    result=scan(radius,stop,on_prefix)
    return dict(radius=radius,through=2*stop,normalized_moment_matches=result['prefixes'],
                checked_mask_pairs=tested,complete_examples=found)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("radius",type=int)
    p.add_argument("half_length",type=int)
    a=p.parse_args()
    if not 2<=a.radius<=a.half_length<=13:
        p.error("Choose 2 <= radius <= half_length <= 13")
    print(json.dumps(complete(a.radius,a.half_length),indent=2))

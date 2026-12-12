"""Independent radius-five upper bound using signed moments, then full histograms."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from readout import histogram
from orientation_search import example, scan, swap


def verify():
    calls=Counter()
    seen=Counter()

    @lru_cache(maxsize=40000)
    def counts(points,n):
        return histogram(points,n)

    @lru_cache(maxsize=5000)
    def viable(n,sites,signs):
        """Enumerate all choices for the remaining neutral orbits, shell by shell."""
        seen[n]+=1
        if n<0:
            return (frozenset(),)
        old=sum(sum(u)<n for u in sites)
        a,b=example(sites,signs)
        open_orbits=[u for u,d in zip(sites[old:],signs[old:]) if not d]
        if n%2==0:
            open_orbits.append((n//2,n//2))
        possible=[]
        for prefix in viable(n-1,sites[:old],signs[:old]):
            for bits in product([0,1],repeat=len(open_orbits)):
                mask=prefix.union(q for p,bit in zip(open_orbits,bits) if bit for q in (p,swap(p)))
                calls[n]+=1
                if counts(mask.union(a),n)==counts(mask.union(b),n):
                    possible.append(mask)
        return tuple(possible)

    def candidate(n,sites,signs):
        if n==8:
            if viable(n,tuple(sites),signs):
                raise ArithmeticError("A surviving full pair was found")
    result=scan(5,8,candidate)
    return dict(normalized_prefixes=result["prefixes"],signed_nodes=result["nodes"],
                distinct_prefixes={n:seen[n] for n in range(9)},
                neutral_tests={n:calls[n] for n in range(9)},
                full_survivors=0)


if __name__=="__main__":
    print(json.dumps(verify(),indent=2))

"""Exact signed first-moment obstructions for the corner-walk inverse problem.

Each position in the vector is one reflection orbit (starting at the axis).
Its digit is the difference of occupied counts between the two images.
At the even-shell midpoint it ranges only from -1 to 1. All other digits
are in {-2,-1,0,1,2}. Use only integer operations for the search.
"""
from math import comb, gcd
import argparse
import json
from itertools import product


def coefficient(n):
    return [comb(n,i)**2 for i in range(n//2+1)]


def block(weights, n, lo, hi):
    """All weighted subtotals on [lo,hi), keeping the digits as a base-5 code."""
    if lo == hi:
        yield 0, 0
        return
    k = hi - 1
    cap = 1 if 2*k == n else 2
    unit = 5**k
    choices = [(x*weights[k], (2+x)*unit) for x in range(-cap,cap+1)]
    for value, code in block(weights,n,lo,k):
        for delta, digit in choices:
            yield value+delta, code+digit


def solutions(n, target=0, limit=400000):
    """Solve sum(W_i * digit_i) = target, with no truncation of solutions.

    For every prefix ending before j the target minus the prefix sum is
    divisible by the gcd of the remaining coefficients. Process a whole
    block between consecutive gcd increases by joining residue classes.
    At the last block, the suffix is empty and equality is exact.
    """
    weights = coefficient(n)
    m = len(weights)
    moduli = [0]*(m+1)
    for i in reversed(range(m)):
        moduli[i] = gcd(moduli[i+1],weights[i])
    candidates = [(0,0)]
    lo = 0
    peak = 1
    for hi in range(1,m+1):
        mod = moduli[hi]
        if hi < m and mod == moduli[lo]:
            continue
        mid = min(range(lo,hi+1), key=lambda k: max(len(candidates)*5**(k-lo),5**(hi-k)))
        if max(len(candidates)*5**(mid-lo),5**(hi-mid)) > limit*10:
            raise RuntimeError(f"Shell {n} block [{lo}, {hi}) exceeds working limit")
        right = {}
        for s,code in block(weights,n,mid,hi):
            if len(right) > limit:
                raise RuntimeError(f"Shell {n} block [{lo}, {hi}) exceeds dictionary limit")
            right.setdefault(s % mod if mod else s, []).append((s,code))
        kept = []
        for u,d in block(weights,n,lo,mid):
            want = target-u
            for p,e in candidates:
                residue = (want-p) % mod if mod else want-p
                for v,f in right.get(residue,()):
                    kept.append((u+p+v,d+e+f))
                    if len(kept)>limit:
                        raise RuntimeError(f"Shell {n} at {hi} exceeds candidate limit")
        if not kept:
            return [],peak
        peak = max(peak,len(kept))
        candidates,lo = kept,hi
    result = []
    for value,code in candidates:
        digits = []
        for _ in weights:
            code,x = divmod(code,5)
            digits.append(x-2)
        assert not code and sum(x*y for x,y in zip(weights,digits)) == value == target
        result.append(tuple(digits))
    return result,peak


def leak(n, digits):
    """Contribution of shell n to the raw first moment at length 2n+2.

    A marked visit splits the walk into two corner-to-pixel walks.
    One part has length n and the other n+2. The longer part has either
    one left step or one down step. Of the x+2 possible positions for the
    left step among horizontal steps, precisely x+1 avoid the boundary.
    """
    def longer(x,y):
        return (x+1)*comb(n+2,x+2) + (y+1)*comb(n+2,y+2)
    return sum(2*d*comb(n,i)*longer(i,n-i) for i,d in enumerate(digits))


def scan(stop):
    records,peak=[],0
    for n in range(stop+1):
        vectors,size=solutions(n)
        peak=max(peak,size)
        assert (0,)*len(coefficient(n)) in vectors
        for digits in sorted(vectors):
            if not any(digits) or next(x for x in digits if x)<0:
                continue  # changing all signs exchanges the images
            value=leak(n,digits)
            extension,_=solutions(n+1,-value)
            records.append(dict(shell=n, differences={i:d for i,d in enumerate(digits) if d},
                                contribution=value, extensions=extension))
    return dict(last_shell=stop,peak_candidates=peak,collisions=records)


def check():
    for n in range(12):
        w = coefficient(n)
        possibilities = [range(-1,2) if 2*i==n else range(-2,3) for i in range(len(w))]
        for target in [0,1,-1,w[-1]]:
            expected = {d for d in product(*possibilities) if sum(x*y for x,y in zip(d,w))==target}
            assert set(solutions(n,target)[0]) == expected
    from readout import histogram
    for n in range(10):
        for i in range(n//2+1):
            data = histogram({(i,n-i)},n+1)
            unit = [int(i==j) for j in range(n//2+1)]
            assert leak(n,unit) == sum(k*v for k,v in data.items())
    print("Brute-force cross-checks through shell 11 and direct walk counts through shell 9 passed.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last",type=int,default=100)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.check:
        check()
    else:
        print(json.dumps(scan(args.last),indent=2))

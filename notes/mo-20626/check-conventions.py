"""Exact order-by-order verification with and without a fixed zero index."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def multiply_one_minus(poly, k):
    out = Counter(poly)
    for d, v in poly.items():
        out[d+k] -= v
    return Counter({d:v for d,v in out.items() if v})


def compare(n):
    groups = [Counter() for _ in range(1 << n)]
    reduced = [Counter() for _ in range(1 << n)]
    for p in permutations(range(1, n+1)):
        parity = sum(a>b for i,a in enumerate(p) for b in p[i+1:]) % 2
        for signs in product((-1,1),repeat=n):
            word = tuple(a*b for a,b in zip(p,signs))
            desc = sum(1<<i for i,(a,b) in enumerate(zip((0,)+word,word)) if a>b)
            signed = (-1)**(parity+signs.count(-1))
            doubled = tuple(-i for i in reversed(word))+(0,)+word
            inv = sum(a>b and (j-i)%2 for i,a in enumerate(doubled)
                      for j,b in enumerate(doubled) if i<j)
            assert not inv % 2
            odd_negative = sum(w<0 for w in word[::2])
            groups[desc][inv//2] += signed
            reduced[desc][inv//2-odd_negative] += signed
    for bit in range(n):
        for mask in range(1<<n):
            if mask & (1<<bit):
                groups[mask].update(groups[mask^(1<<bit)])
                reduced[mask].update(reduced[mask^(1<<bit)])
    num = Counter({0:1})
    for k in range(1,n+1):
        num = multiply_one_minus(num,k)
    differences = 0
    for mask, poly in enumerate(groups):
        cuts = [i for i in range(n) if mask & (1<<i)] + [n]
        denominator = list(range(1,cuts[0]+1))
        for a,b in zip(cuts,cuts[1:]):
            denominator.extend(range(2,b-a+1,2))
        for k in denominator:
            poly = multiply_one_minus(poly,k)
        assert poly == num
        if reduced[mask] != groups[mask]:
            differences += 1
    return differences


if __name__ == "__main__":
    for n in range(1,7):
        print(n, factorial(n)*2**n, 2**n, compare(n))


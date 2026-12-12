"""Bound P(minimum matching cost > budget) under independent exponential costs.

Implements Wästlund, arXiv:2602.07563, (40)-(41). No zero-free conjecture
is needed for this calculation. Arithmetic before inversion is rational.
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import argparse

# A rational function of the Laplace variable s is represented by
# {(a,r): c} for c/(s+a)^r. The only polynomial term needed is constant.
ONE = (F(0), 0)


def add(out, key, value):
    v = out.get(key, F(0)) + value
    if v:
        out[key] = v
    else:
        out.pop(key, None)


def combine(parts):
    out = {}
    for factor, terms in parts:
        for key, c in terms.items():
            add(out, key, c*factor)
    return out


def times_s(terms):
    out = {}
    for (a, r), c in terms.items():
        if not r:
            raise ArithmeticError("Constant term before multiplying by s")
        add(out, (a,r-1) if r>1 else ONE, c)
        add(out, (a,r), -a*c)
    return out


def divide(terms, rate):
    """Divide by s+rate, retaining poles of every multiplicity."""
    out = {}
    for (a, r), c in terms.items():
        if a == rate:
            add(out, (a,r+1), c)
            continue
        while r:
            c /= rate-a
            add(out, (a,r), c)
            c, r = -c, r-1
        add(out, (rate,1), c)
    return out


def transform(k,m,n):
    if any(type(x) is not int for x in (k,m,n)) or not 1 <= k <= min(m,n):
        raise ValueError("Need positive integral k, m and n with k at most both dimensions")
    old = [{ONE:F(1)}]
    for i in range(1,k+1):
        d = n-k+i
        row = []
        for j in range(i):
            rate = F((m-j)*d,i-j)
            pieces = [(F(d,i-j),old[j])]
            if j:
                pieces.extend([(rate,old[j-1]),(-F((i-j+1)*(m-j),i-j),times_s(row[-1]))])
            row.append(divide(combine(pieces),rate))
        row.append(combine([(F(1),old[-1]),(-F(1,d),times_s(row[-1]))]))
        if ONE in row[-1] or sum(c/a**r for (a,r),c in row[-1].items()) != 1:
            raise ArithmeticError("Transform failed normalization")
        old = row
    return old[-1]


def survival_terms(k,m,n):
    """Invert (1-F(-s))/s into a sum of c*t^p*exp(-a*t)."""
    terms = {}
    for (a,r), c in transform(k,m,n).items():
        for j in range(1,r+1):
            add(terms,(a,j-1),c/(a**(r+1-j)*factorial(j-1)))
    return terms


@lru_cache(maxsize=2048)
def exp_minus(x, bits):
    """Rational enclosure by alternating series and outward-rounded squaring."""
    x = F(x)
    if x < 0:
        raise ValueError("Negative exponent magnitude")
    if not x:
        return F(1), F(1)
    if x >= bits:  # e > 2
        return F(0), F(1, 1 << bits)
    shifts = 0
    while x > 1:
        x /= 2
        shifts += 1
    scale = 1 << (bits+shifts+6)
    term = total = F(1)
    r = 0
    while True:
        r += 1
        term *= -x/r
        other = total+term
        if abs(term)*scale <= 1:
            break
        total = other
    lo = (scale*min(total,other))//1
    hi = -((-scale*max(total,other))//1)
    for _ in range(shifts):
        lo = (lo*lo)//scale
        hi = -((-hi*hi)//scale)
    return F(lo,scale), F(hi,scale)


def risk(terms, t, digits=12):
    if t < 0 or not 1 <= digits <= 100:
        raise ValueError("Use a nonnegative budget and between 1 and 100 decimal places")
    grouped = {}
    for (a,p), c in terms.items():
        add(grouped,a,c*t**p)
    size = sum(map(abs,grouped.values()),F(0))
    bits = (10**digits).bit_length() + max(0,size.numerator.bit_length()-size.denominator.bit_length()) + 12
    while True:
        low = high = F(0)
        for a,c in grouped.items():
            lo,hi = exp_minus(a*t,bits)
            low += c*(lo if c>0 else hi)
            high += c*(hi if c>0 else lo)
        if high < 0 or low > 1:
            raise ArithmeticError("Probability outside [0,1]")
        if (high-low)*10**digits <= 1:
            return max(F(0),low),min(F(1),high)
        bits *= 2

def printed(x, places, upper=False):
    scale = 10**places
    i = -((-x*scale)//1) if upper else (x*scale)//1
    return f"{i//scale}.{i%scale:0{places}d}"


def interval(low,high,places):
    return "["+printed(low,places)+", "+printed(high,places,True)+"]"


def bracket(terms, target, places):
    """Return two budgets with certified probabilities on opposite sides."""
    if not 0 < target < 1:
        raise ValueError("Tail probability must be strictly between zero and one")
    left,right = F(0),F(1)
    while risk(terms,right,places+5)[1] > target:
        right *= 2
    while (right-left)*10**places > 1:
        mid = (left+right)/2
        for precision in (places+5,places+15,100):
            lo,hi = risk(terms,mid,precision)
            if hi <= target:
                right = mid
                break
            if lo > target:
                left = mid
                break
        else:
            raise ArithmeticError("Unresolved threshold at requested precision")
    return left,right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["k","m","n"]:
        parser.add_argument(arg,type=int)
    parser.add_argument("--mean",type=F,default=F(1),help="Mean individual cost, positive")
    parser.add_argument("--budget",type=F,help="Total cost threshold")
    parser.add_argument("--tail",type=F,help="Find budget for a target overrun probability")
    parser.add_argument("--places",type=int,default=8)
    args = parser.parse_args()
    if args.mean <= 0 or not 1 <= args.places <= 35:
        parser.error("Use positive mean and 1–35 places")
    if args.budget is None and args.tail is None:
        parser.error("Specify --budget or --tail")
    t = survival_terms(args.k,args.m,args.n)
    scaled = {(a/args.mean,p): c/args.mean**p for (a,p),c in t.items()}
    expected = sum(c*factorial(p)/a**(p+1) for (a,p),c in scaled.items())
    print("Expected optimal total cost", interval(expected,expected,args.places))
    if args.budget is not None:
        print("Probability of exceeding budget",interval(*risk(scaled,args.budget,args.places+3),args.places))
    if args.tail is not None:
        print("Budget at requested tail probability",interval(*bracket(scaled,args.tail,args.places+1),args.places))


if __name__ == "__main__":
    main()

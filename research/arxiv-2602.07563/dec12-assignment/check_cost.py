"""Check recurrence, partial fractions, expected values and inversion separately."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import factorial
from matching_cost import survival_terms, transform, exp_minus, risk, bracket


def direct(k,m,n,s):
    prev = [Q(1)]
    for i in range(1,k+1):
        row = []
        for j in range(i+1):
            b = n-k+i
            if j == i:
                row.append(prev[j-1]-s*row[j-1]/b)
            else:
                a = m-j
                num = b*prev[j]
                if j:
                    num += a*(b*prev[j-1]-(i-j+1)*s*row[j-1])
                row.append(num/(a*b+(i-j)*s))
        prev = row
    return prev[k]


def dec(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def check():
    with localcontext() as ctx:
        ctx.prec=130
        for a in (Q(1,100),Q(1),Q(5),Q(195,2),Q(10000)):
            lo,hi=exp_minus(a,140)
            assert dec(lo) <= (-dec(a)).exp() <= dec(hi)
            assert hi-lo <= Q(1,2**140)
        cases = repeated = 0
        for k in range(1,10):
            for m,n in [(k,k),(k,2*k),(k+2,k+3),(8*k**3+3,k+1),(4*k*k,5*k*k)]:
                f = transform(k,m,n)
                assert f==transform(k,n,m)
                terms = survival_terms(k,m,n)
                if any(r>1 for a,r in f):
                    repeated += 1
                expected = sum(Q(1,(m-i)*(n-j)) for i in range(k) for j in range(k-i))
                assert expected==sum(c*factorial(p)/a**(p+1) for (a,p),c in terms.items())
                assert min(a for a,r in f)==Q(m*n,k)
                for s in [Q(1),Q(m*n,2*k),Q(m*n,k),Q(137,9)]:
                    val = direct(k,m,n,s)
                    assert val==sum(c/(s+a)**r for (a,r),c in f.items())
                    assert (1-val)/s==sum(c*factorial(p)/(s+a)**(p+1) for (a,p),c in terms.items())
                for t in [Q(0),expected/2,expected,2*expected,20*expected]:
                    lo,hi = risk(terms,t,18)
                    approx = sum(dec(c*t**p)*(-dec(a*t)).exp() for (a,p),c in terms.items())
                    tol=Decimal("1e-100")
                    assert dec(lo)-tol<=approx<=dec(hi)+tol
                    assert hi-lo <= Q(1,10**18)
                cases += 1
        assert repeated
        c = survival_terms(5,12,20)
        lo,hi = bracket(c,Q(1,20),12)
        assert risk(c,lo,22)[0]>Q(1,20)>=risk(c,hi,22)[1]
        assert hi-lo<=Q(1,10**12)
        assert risk(c,Q(1428,10000),16)[0]>Q(1,20)>=risk(c,Q(1429,10000),16)[1]
        print(f"{cases} cases, including {repeated} with repeated poles. Probability and budget bounds passed.")


if __name__=="__main__":
    check()

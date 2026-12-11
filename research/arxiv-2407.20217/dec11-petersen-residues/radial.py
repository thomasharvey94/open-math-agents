"""Exact curvature and Taylor estimates for integer Petersen chain lengths."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, isqrt

EDGES = ([(i,(i+1)%5) for i in range(5)] + [(i+5,5+(i+2)%5) for i in range(5)]
         + [(i,i+5) for i in range(5)])
N = 15
INDEX = range(N)
DEGREES = range(2,7)
LOWER = {2:1,3:11,4:54,5:146,6:200}


def connected(failed):
    reach=1
    while True:
        before=reach
        for i,(a,b) in enumerate(EDGES):
            if not failed>>i&1 and (reach>>a&1 or reach>>b&1):
                reach|=(1<<a)|(1<<b)
        if before==reach:
            return reach==(1<<10)-1


@cache
def masks(n):
    return tuple(sum(1<<i for i in s) for s in combinations(INDEX,n))


def extensions(k):
    h=[0]*(1<<N)
    for s in masks(k):
        h[s]=int(connected(s))
    for i in INDEX:
        for s in range(1<<N):
            if not s>>i&1:
                h[s]+=h[s|1<<i]
    return h


def psd(a):
    """Exact symmetric elimination, including singular positive semidefinite matrices."""
    a=[[F(x) for x in row] for row in a]
    for i in range(len(a)):
        d=a[i][i]
        if d<0:
            return False
        if d==0:
            if any(a[i][j] for j in range(i+1,len(a))):
                return False
        else:
            for j in range(i+1,len(a)):
                for l in range(j,len(a)):
                    a[j][l]-=a[i][j]*a[i][l]/d
    return True


def directional_bounds(k,h):
    """Upper bounds on the first-index flattening of each centered coefficient tensor."""
    grams=[]
    for s in range(k):
        gram=[[0]*N for _ in INDEX]
        for mask in masks(s):
            ext=[0 if mask>>i&1 else h[mask|1<<i] for i in INDEX]
            for i,x in enumerate(ext):
                if x:
                    for j in range(i,N):
                        gram[i][j]+=x*ext[j]
        grams.append(gram)
    b={}
    for j in range(3,k+1):
        a=[[F(0)]*N for _ in INDEX]
        for s in range(j):
            scale=(comb(j-1,s)*F(-1,N)**(j-1-s)*(factorial(k-1-s)//factorial(k-j))**2
                   *F(factorial(s),factorial(j)**2))
            for i in INDEX:
                for l in range(i,N):
                    a[i][l]+=scale*grams[s][i][l]
                    a[l][i]=a[i][l]
        # Restrict to sum-zero first-index vectors using the (nonorthogonal)
        # basis e_i-e_14. Its Gram matrix is I+11^T.
        restricted=[[a[i][l]-a[i][-1]-a[-1][l]+a[-1][-1] for l in range(N-1)] for i in range(N-1)]
        def test(tenths):
            val=F(tenths,10)**2
            return psd([[val*(1+int(i==l))-restricted[i][l] for l in range(N-1)] for i in range(N-1)])
        lo,hi=0,1
        while not test(hi):
            hi*=2
        while hi-lo>1:
            mid=(lo+hi)//2
            if test(mid):
                hi=mid
            else:
                lo=mid
        b[j]=F(hi,10)
    return b


def data(k):
    h=extensions(k)
    assert len({h[1<<i] for i in INDEX})==1
    a=[[0 if i==j else -h[(1<<i)|(1<<j)] for j in INDEX] for i in INDEX]
    assert psd([[a[i][j]-a[-1][j]-a[i][-1]+a[-1][-1]-LOWER[k]*(1+int(i==j))
                 for j in range(N-1)] for i in range(N-1)])
    return h,directional_bounds(k,h)


def rounded_root(x):
    scale=10**4
    return F(isqrt(x.numerator*scale**2//x.denominator)+1,scale)


def root_lower(x):
    scale=10**6
    return F(isqrt(x.numerator*scale**2//x.denominator),scale)


def determinant_gap(coeff,r,shell):
    """Coefficients of f6(reference)-2000*(t+5s)*(t-s)^5 in ascending t."""
    radius2=F(r*(N-r),N)+2*shell
    s=root_lower(radius2/300)
    upper=[F(0)]*7
    for i in range(6):
        c=comb(5,i)*(-s)**(5-i)
        upper[i]+=2000*c*5*s
        upper[i+1]+=2000*c
    return [a-b for a,b in zip(reversed(coeff),upper)]


def shifted_positive(coeff,base):
    # coeff[i] is the coefficient of t^i, so compare at t=base+y (y>=0).
    shifted=[sum(c*comb(i,l)*base**(i-l) for i,c in enumerate(coeff) if i>=l)
             for l in range(len(coeff))]
    return shifted[0]>0 and all(v>=0 for v in shifted)


def balanced_taylor(k,h,bits,r):
    out=[F(0)]*(k+1)
    for j in range(k+1):
        num=sum(h[s]*(N-r)**((s&bits).bit_count())*(-r)**(j-(s&bits).bit_count()) for s in masks(j))
        out[j]=F(num,N**j)
    return out


def reference(r,ds):
    # Pick a reproducible balanced arrangement using the exact quadratic scores.
    # The definitive Taylor comparisons below certify this chosen point.
    def score(s):
        indices=[i for i in INDEX if s>>i&1]
        return sum(sum(ds[k][0][1<<i|1<<j] for i,j in combinations(indices,2))
                   * (200000//LOWER[k]) for k in DEGREES)
    return max(masks(r),key=score)


def run(taylor_only=False):
    ds={k:data(k) for k in DEGREES}
    for k,(_,b) in ds.items():
        print("degree",k,"operator norm upper bounds", {j:str(x) for j,x in b.items()})
    for r in range(1,15):
        bits=reference(r,ds)
        radius2=F(r*(N-r),N)+2
        norm=rounded_root(radius2)
        thresholds=[]
        for k in DEGREES:
            h,b=ds[k]
            coeff=balanced_taylor(k,h,bits,r)
            coeff[2]+=LOWER[k]*radius2/2
            assert coeff[2]>0
            for j in range(3,k+1):
                power=radius2**(j//2)*(norm if j%2 else 1)
                coeff[j]-=b[j]*power
            polynomial=coeff[2:][::-1]
            q=0
            while not shifted_positive(polynomial,q+F(r,N)):
                q+=1
            if k==6 and not taylor_only:
                sharp=determinant_gap(balanced_taylor(k,h,bits,r),r,1)
                assert shifted_positive(sharp,1+F(r,N))
                q=min(q,1)
            assert q<=5
            thresholds.append(q)
        print("residue",r,"q floors",*thresholds,"reference mask",bits,flush=True)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--taylor-only",action="store_true",
                        help="verify all degrees for q>=5 without using the determinant inequality")
    run(parser.parse_args().taylor_only)

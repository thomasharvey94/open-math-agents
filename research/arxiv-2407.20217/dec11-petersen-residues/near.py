"""Close the degree-five residual cases at q=2,3 by exact binary differences."""
from fractions import Fraction as F
from itertools import combinations
from radial import (DEGREES,INDEX,LOWER,N,balanced_taylor,data,reference,
                    rounded_root,shifted_positive)


def table(k,h,q):
    # Multiaffine Taylor expansion at the equal point, summed over submasks.
    values=[h[s]*q**(k-s.bit_count()) if s.bit_count()<=k else 0 for s in range(1<<N)]
    for i in INDEX:
        bit=1<<i
        for s in range(1<<N):
            if s&bit:
                values[s]+=values[s^bit]
    return values


def cutoff(k,h,b,r,bits,q):
    coeff=balanced_taylor(k,h,bits,r)
    for shell in (1,2,3):
        radius2=F(r*(N-r),N)+2*shell
        root=rounded_root(radius2)
        gap=list(coeff)
        gap[2]+=LOWER[k]*radius2/2
        for j,v in b.items():
            gap[j]-=v*radius2**(j//2)*(root if j%2 else 1)
        if shifted_positive(gap[2:][::-1],q+F(r,N)):
            return shell
    raise AssertionError("The excluded region starts outside the implemented shells")


def compare(values,refs,limits):
    counts=[0]*N
    maxima=[None]*N
    def record(r,ell,value):
        if 0<r<N and ell<limits[r]:
            assert value<refs[r]
            counts[r]+=1
            maxima[r]=value if maxima[r] is None else max(value,maxima[r])
    for mask,base in enumerate(values):
        n=mask.bit_count()
        absent=[i for i in INDEX if not mask>>i&1]
        d={i:values[mask|1<<i]-base for i in absent}
        for i in absent:
            for a in (-1,2):
                record(n+a,1,base+a*d[i])
        for i,j in combinations(absent,2):
            d2=values[mask|1<<i|1<<j]-base-d[i]-d[j]
            for a,b in ((-1,-1),(-1,2),(2,-1),(2,2)):
                record(n+a+b,2,base+a*d[i]+b*d[j]+a*b*d2)
    return counts,maxima


def run():
    ds={k:data(k) for k in DEGREES}
    refs=[0]+[reference(r,ds) for r in range(1,N)]
    h,b=ds[5]
    for q in (2,3):
        limits=[0]+[cutoff(5,h,b,r,refs[r],q) for r in range(1,N)]
        values=table(5,h,q)
        refs_val=[values[s] for s in refs]
        for r in range(1,N):
            t=q+F(r,N)
            assert refs_val[r]==sum(c*t**(5-j) for j,c in enumerate(balanced_taylor(5,h,refs[r],r)))
        counts,maxima=compare(values,refs_val,limits)
        print("q",q,"radial exclusion from shells",limits[1:])
        print("q",q,"directly checked allocations",counts[1:],"total",sum(counts))
        print("q",q,"minimum witnessed degree-five advantage per checked residue",
              [refs_val[i]-maxima[i] if counts[i] else None for i in range(1,N)])


if __name__=="__main__":
    run()

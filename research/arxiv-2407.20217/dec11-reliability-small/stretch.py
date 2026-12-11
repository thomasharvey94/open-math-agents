"""A finite polynomial certificate for infinitely many equal-chain subdivisions."""
from collections import Counter
from itertools import combinations
from math import comb
from small import components, examine

PETERSEN=tuple((i,(i+1)%5) for i in range(5))+tuple((i+5,(i+2)%5+5) for i in range(5))+tuple((i,i+5) for i in range(5))


def petersen_bins():
    bins=[[Counter() for _ in range(7)] for _ in range(15)]
    for f in range(7):
        for failed in combinations(range(15),f):
            if len(set(components(10,[e for k,e in enumerate(PETERSEN) if k not in failed])))!=1:
                continue
            for b,terms in enumerate(bins):
                terms[f][sum(e<b for e in failed)]+=1
    return bins


def gap_polynomial(m,r,q,f,terms,upper):
    """Ascending monomial coefficients in t; each chain has length mt+q or mt+q+1."""
    coeffs=[]
    for i in range(f+1):
        total=0
        for k,c in terms.items():
            for h in range(max(0,i-(f-k)),min(k,i)+1):
                total+=c*comb(k,h)*comb(f-k,i-h)*(q+1)**(k-h)*q**(f-k-i+h)*m**i
        coeffs.append(total-upper*comb(f,i)*r**(f-i)*15**i)
    return coeffs


def verify_family(n,upper,bins):
    m=n+5
    # ell=r+15*t with t nonnegative and r running through 2 to 16.
    minimum=[None]*7
    for r in range(2,17):
        q,b=divmod(m*r,15)
        if q==0:
            # The zero chains are precisely range(b,15). Verify they form a forest.
            assert len(set(components(10,PETERSEN[b:])))==10-(15-b)
        for f,terms in enumerate(bins[b]):
            def gap(t):
                short=m*t+q
                return (sum(c*(short+1)**k * short**(f-k) for k,c in terms.items())
                        -(r+15*t)**f*upper[6-f])
            values=[gap(t) for t in range(f+1)]
            first=values[0]
            coeffs=gap_polynomial(m,r,q,f,terms,upper[6-f])
            assert all(z>=0 for z in coeffs),(n,r,f,coeffs)
            assert all(sum(z*t**i for i,z in enumerate(coeffs))==v for t,v in enumerate(values))
            if minimum[f] is None or first<minimum[f]: minimum[f]=first
            for k in range(f+1):
                assert values[0]>=0, (n,r,f,k,values[0])
                if k==0 and f==2: assert values[0]>0,(n,r)
                values=[v-u for u,v in zip(values,values[1:])]
    return minimum


if __name__=="__main__":
    bins=petersen_bins()
    print("Petersen connected deletion counts",[sum(z.values()) for z in bins[0]])
    for n in range(1,6):
        print(n,"least gaps by f among the 15 residues at t=0",verify_family(n,examine(n),bins))
    for n,upper in ((6,(224,370,310,163,55,11,1)),(6,(225,368,309,163,55,11,1)),
                    (7,(432,612,456,216,66,12,1)),(8,(720,948,648,280,78,13,1)),
                    (9,(1200,1448,902,356,91,14,1))):
        print(n,"least gaps by f among the 15 residues at t=0",verify_family(n,upper,bins))

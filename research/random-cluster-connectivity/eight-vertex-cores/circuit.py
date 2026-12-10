from fractions import Fraction as F
from itertools import combinations
edges=[(0,1),(1,2),(2,3),(0,3),(2,4),(4,5),(3,5),(4,6),(6,7),(5,7)]
def joint(q,odds):
    masses=[F(0)]*4
    for word in range(1<<len(edges)):
        block=list(range(8))
        for i,(a,b) in enumerate(edges):
            if word>>i&1:
                a,b=block[a],block[b]
                block=[a if v==b else v for v in block]
        k=len(set(block))
        if q is None and word.bit_count()!=8-k:continue
        weight=odds**word.bit_count()*(F(1) if q is None else q**k)
        code=2*int(block[0]==block[6])+int(block[1]==block[7])
        masses[code]+=weight
    total=sum(masses)
    return [(masses[2]+masses[3])/total,(masses[1]+masses[3])/total,masses[3]/total]
if __name__=='__main__':
    for q,odds in ((F(1,4),F(2)),(None,F(4)),(None,F(9))):
        a,b,c=joint(q,odds)
        print(q,odds,a,b,c,'product',a*b,'cov',c-a*b,tuple(float(v) for v in (a,b,c,a*b)))

"""Optimal mean first disconnection time for equal independent exponential lifetimes."""
import argparse
from fractions import Fraction
from math import comb

from planner import layouts


SMALL = {
    7: [(None,(1,7,21,35,35,21,7))],
    8: [(None,(1,8,28,56,70,54,21))],
    9: [(None,(1,9,36,84,124,113,51))],
    10: [(None,(1,10,45,120,205,222,125))],
    11: [('A',(1,11,55,163,310,370,224)),('B',(1,11,55,163,309,368,225))],
    12: [(None,(1,12,66,216,456,612,432))],
    13: [(None,(1,13,78,280,648,948,720))],
    14: [(None,(1,14,91,356,902,1448,1200))],
}


def mean_time(m,counts):
    return sum(Fraction(v,(m-k)*comb(m,k)) for k,v in enumerate(counts))


def audit():
    from balanced_frontier import differences
    from math import prod
    for r in [5,6,7,9]:
        def numerator(q):
            m = 15*q+r
            a,b = layouts(m)
            num = (mean_time(m,a[1])-mean_time(m,b[1]))*prod(m-j for j in range(7))
            assert num.denominator == 1
            return num.numerator
        # d_k has degree <=k, and the multiplier (m-k-1)...(m-6)
        # has degree 6-k. Seven samples determine the degree <=6 polynomial.
        coeff = differences([numerator(q) for q in range(1,8)])
        assert coeff[0] > 0 and min(coeff) >= 0
        print('Residue',r,'exact Newton coefficients of scaled mean advantage:',coeff)
    assert mean_time(11,SMALL[11][0][1]) > mean_time(11,SMALL[11][1][1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('links',type=int)
    parser.add_argument('--link-mean',type=Fraction,default=Fraction(1),
                        help='Mean lifetime of each physical link, in the same time units as the result')
    parser.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    if args.links < 6 or args.link_mean <= 0:
        parser.error('Use at least six links and a positive mean link lifetime.')
    if args.audit:
        audit()
    if args.links == 6:
        print('One site stays connected for all time.')
    else:
        rows = SMALL[args.links] if args.links<15 else layouts(args.links)
        values = [(mean_time(args.links,c)*args.link_mean,mask) for mask,c in rows]
        for value,mask in values:
            print('Template',mask,'mean time to first disconnection:',value,'approximately',float(value))
        assert values[0][0] == max(v for v,_ in values)

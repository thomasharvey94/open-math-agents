"""Exact sensor-count certificate and independent numerical conditional-variance check."""
from fractions import Fraction as F
from itertools import combinations
from math import exp


def log_bounds(q):
    assert q >= 1
    t=(q-1)/(q+1)
    partial=sum(2*t**(2*k+1)/(2*k+1) for k in range(16))
    return partial, partial + 2*t**33/(33*(1-t*t))


def allowed_gaps(rho, tau):
    low_b,high_b=log_bounds(1/(1-tau))
    low_g,high_g=log_bounds((1+tau)/(1-tau))
    return (rho*low_b/2,rho*high_b/2), (rho*low_g,rho*high_g)


def equal_pairs(nsites, length, separation):
    return [F(i)*(length-separation)/(nsites-1)+offset
            for i in range(nsites) for offset in [0,separation]]


def verify_deletions(pos, faults, length, end_limit, gap_limit):
    for d in combinations(range(len(pos)),faults):
        keep=[x for i,x in enumerate(pos) if i not in d]
        assert max(keep[0],length-keep[-1]) <= end_limit
        assert all(v-u <= gap_limit for u,v in zip(keep,keep[1:]))


def matrix_check():
    import numpy as np
    rho=200
    pos=np.array([0,48,250,481,599,712,997],dtype=float)
    K=np.exp(-np.abs(pos[:,None]-pos[None,:])/rho)
    values=[]
    for x in np.linspace(0,1000,101):
        b=np.exp(-np.abs(pos-x)/rho)
        observed=1-b@np.linalg.solve(K,b)
        left=pos[pos<=x]; right=pos[pos>=x]
        if x in pos:
            predicted=0.
        elif not len(left) or not len(right):
            predicted=1-exp(-2*min(abs(pos-x))/rho)
        else:
            a=exp(-(x-left[-1])/rho); b=exp(-(right[0]-x)/rho)
            predicted=(1-a*a)*(1-b*b)/(1-(a*b)**2)
        values.append(abs(predicted-observed))
    assert max(values)<1.e-12
    return max(values)


if __name__ == "__main__":
    rho,tau,length=F(200),F(1,10),F(1000)
    (blo,bhi),(glo,ghi)=allowed_gaps(rho,tau)
    # Even the upper envelopes for 25 effective sensor locations fall short.
    assert 2*bhi+24*ghi < length < 2*blo+25*glo
    for faults in range(4):
        minimum=(faults+1)*26
        assert (minimum-1)//(faults+1)==25
        print("arbitrary device failures",faults,"minimum devices",minimum)
    points=equal_pairs(26,length,F(10))
    verify_deletions(points,1,length,blo,glo)
    assert min(y-x for x,y in zip(points,points[1:]))==10
    worse=max(1-exp(-20/200),(1-exp(-39.6/200))/(1+exp(-39.6/200)))
    print("52-sensor design, 10 m minimum separation; worst variance fraction",worse)
    print("endpoint and gap limits (m)",float(blo),float(glo))
    print("maximum disagreement with direct matrix conditioning:", matrix_check())

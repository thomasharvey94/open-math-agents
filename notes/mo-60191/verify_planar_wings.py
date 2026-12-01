"""Exact centroid, reflection clipping, and boundary lengths for the seven-vertex family."""

from fractions import Fraction as Q
from math import sqrt


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def diff(a, b):
    return a[0]-b[0], a[1]-b[1]


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def verify(h, k, w, scale):
    h, k, w, scale = map(Q, (h, k, w, scale))
    height = 4*(k-h)/(3*(k+h)**2*h*w**2)+2*h*w/3
    m = (height-1)/h
    assert 0 < h < k and 0 < w < m
    u, u0 = 2/(h+k), 1/k
    delta = u-u0
    end = m+u
    raw = [(-end,1-h*u),(-m,-1),(0,-height),(m,-1),(end,1-h*u),
           (w,height-h*w),(-w,height-h*w)]
    poly = [(x*scale,Q(y)) for x,y in raw]
    assert all(cross(diff(q,p),diff(r,q))>0
               for p,q,r in zip(poly,poly[1:]+poly[:1],poly[2:]+poly[:2]))
    area2 = sum(cross(p,q) for p,q in edges(poly))
    moment6 = [sum((p[i]+q[i])*cross(p,q) for p,q in edges(poly)) for i in range(2)]
    assert area2 > 0 and moment6 == [0,0]
    neg = [(-x,-y) for x,y in poly]
    # Coefficients of sqrt(scale^2), sqrt(scale^2+h^2), sqrt(scale^2+k^2).
    lengths = [[Q(0)]*3 for _ in range(3)]
    for p,q in edges(poly):
        v=diff(q,p)
        start, stop = Q(0), Q(1)
        coincident=False
        for a,b in edges(neg):
            d=diff(b,a)
            intercept, slope = cross(d,diff(p,a)), cross(d,v)
            if slope>0:
                start=max(start,-intercept/slope)
            elif slope<0:
                stop=min(stop,-intercept/slope)
            elif intercept<0:
                start,stop=Q(1),Q(0)
                break
            elif intercept==0:
                coincident=True
        closed=max(Q(0),stop-start)
        fractions=(1-closed,0 if coincident else closed,closed if coincident else 0)
        width=abs(v[0])/scale
        slope=abs(v[1])/width
        col=(Q(0),h,k).index(slope)
        for row,frac in zip(lengths,fractions):
            row[col]+=frac*width
    assert lengths==[[0,2*(w+u),2*delta],[2*w,0,2*u0],[0,4*(m-w),0]],lengths
    return poly,area2,lengths


if __name__=="__main__":
    poly,area2,lengths=verify(1,7,Q(1,28),24)
    assert lengths == [[0,Q(4,7),Q(3,14)],[Q(1,14),0,Q(2,7)],[0,Q(8147,21),0]]
    assert 8*24+75>2*124 and 24**2<577
    print("Seven vertices, strict convexity, positive area, and both zero first moments verified.")
    print("Exterior, interior, common exact length coefficients:",lengths)
    print("Ratio (8 sqrt(577)+75)/124 =", (8*sqrt(577)+75)/124)
    for n in (3,5,10,100,1000,10000):
        verify(1,n,Q(1,n*n),n*n)
        w,u,u0=Q(1,n*n), Q(2,n+1),Q(1,n)
        a,b=sqrt(n**4+1),sqrt(n**4+n**2)
        ratio=((w+u)*a+(u-u0)*b)/(w*n*n+u0*b)
        print(f"n={n:5d}    ratio={ratio:.10f}")

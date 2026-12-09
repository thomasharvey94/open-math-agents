"""Verified brackets on the largest clipped covariance at a fixed raw correlation.

The two inputs have standard normal marginals. The clipping levels may differ.
SciPy proposes assignments and quantiles. Integer dual inequalities and
outward-rounded analytic integral bounds validate the returned brackets.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
import math
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.special import ndtri

from intervals import Bound, ZERO, ONE, SCALE, density_cdf


GRID = 10**12
Q = 10**5
LAMBDA_DEN = 2**16


def rational(value):
    f = Fraction(value)
    return Bound.fraction(f.numerator,f.denominator)


def quantile_density(i,n):
    if i == 0:
        return ZERO,density_cdf(ZERO)[0]
    if i == n:
        return None,ZERO
    guess = math.floor(float(ndtri((1+i/n)/2))*GRID)
    a,b=Bound.fraction(guess-2,GRID),Bound.fraction(guess+3,GRID)
    da,fa=density_cdf(a)
    db,fb=density_cdf(b)
    if fa.hi*n > i*SCALE or fb.lo*n < i*SCALE:
        raise ArithmeticError("quantile not enclosed")
    return Bound(a.lo,b.hi),Bound(db.lo,da.hi)


def rounded(values):
    return np.array([((x.lo+x.hi)*Q+SCALE)//(2*SCALE) for x in values],dtype=np.int64)


class BinMoments:
    def __init__(self,mean,second):
        self.mean=mean
        self.rounded=rounded(mean)
        proxies=[Bound.fraction(int(v),Q) for v in self.rounded]
        proxy2=sum((v*v for v in proxies),ZERO).over(len(mean))
        cross=sum((x*v for x,v in zip(mean,proxies)),ZERO).over(len(mean))
        self.rms=second.sqrt()
        self.proxy_norm=proxy2.sqrt()
        self.error=(second+proxy2-cross.times(2)).sqrt()


def clipped_bins(t,edges,raw):
    n=len(raw.mean)
    d,f=density_cdf(t)
    means=[]
    for i,((l,dl),(r,dr)) in enumerate(zip(edges,edges[1:])):
        if l.lo >= t.hi:
            means.append(t)
        elif r is not None and r.hi <= t.lo:
            means.append(raw.mean[i])
        elif l.hi <= t.lo and (r is None or t.hi <= r.lo):
            means.append(((dl-d)+t*(Bound.fraction(i+1,n)-f)).times(n))
        else:
            raise ArithmeticError("quantile and clip intervals overlap; refine the brackets")
    second=ONE-((ONE-t*t)*(ONE-f)+t*d)
    return BinMoments(means,second)


def product_error(a,b):
    v=a.error*b.rms+a.proxy_norm*b.error
    w=a.rms*b.error+a.error*b.proxy_norm
    return min(v.hi,w.hi)


def exact_dual(cost,matching):
    """Feasible integer assignment dual; valid even if matching was suboptimal."""
    n=len(matching)
    # Reorder constraints so row j is matched to column j.
    rows=cost[np.argsort(matching)]
    differences=rows-rows.diagonal()[:,None]
    v=np.zeros(n,dtype=np.int64)
    # Any iterates provide a valid bound in the final check. Stop at a fixed point
    # or if potentials get too large for the next signed 64-bit operation.
    for _ in range(n):
        if int(v.max()) > 2**58:
            break
        new=(differences+v[:,None]).max(axis=0)
        if np.array_equal(new,v):
            break
        v=new
    u=(cost-v[None,:]).max(axis=1)
    if not (u[:,None]+v[None,:]>=cost).all():
        raise ArithmeticError("invalid assignment dual")
    return sum(map(int,u))+sum(map(int,v))


class CouplingBounds:
    def __init__(self,n,a,b):
        if not 2 <= n <= 2048:
            raise ValueError("use between 2 and 2048 cells")
        if min(a.lo,b.lo)<0 or max(a.hi,b.hi)>8*SCALE:
            raise ValueError("clip thresholds must be in [0,8]")
        self.n=n
        edges=[quantile_density(i,n) for i in range(n+1)]
        raw_mean=[(dl-dr).times(n) for (_,dl),(_,dr) in zip(edges,edges[1:])]
        self.u=BinMoments(raw_mean,ONE)
        self.f=clipped_bins(a,edges,self.u)
        self.g=clipped_bins(b,edges,self.u)
        small,large=(a,b) if a.lo<=b.lo else (b,a)
        _,fs=density_cdf(small)
        dl,fl=density_cdf(large)
        self.endpoint=ONE-((ONE-fs)+small*(dl-large*(ONE-fl)))
        self.x=np.outer(self.u.rounded,self.u.rounded)
        self.y=np.outer(self.f.rounded,self.g.rounded)
        maximum=(int(abs(self.x).max())+int(abs(self.y).max()))*LAMBDA_DEN
        if maximum>=2**58:
            raise OverflowError("proxy costs exceed the integer verifier's range")
        self.raw_error=product_error(self.u,self.u)
        self.clip_error=product_error(self.f,self.g)

    @lru_cache(maxsize=128)
    def probe(self,k):
        original=self.y*LAMBDA_DEN-self.x*k
        cost=abs(original)
        _,matching=linear_sum_assignment(cost,maximize=True)
        dual=exact_dual(cost,matching)
        upper=Bound.fraction(dual,self.n*LAMBDA_DEN*Q**2)
        upper+=Bound(0,self.clip_error)+Bound(0,self.raw_error).times(k).over(LAMBDA_DEN)
        actual_rho,actual_clip=ZERO,ZERO
        for i,j in enumerate(matching):
            sign=1 if original[i,j]>=0 else -1
            actual_rho+=(self.u.mean[i]*self.u.mean[j]).times(sign)
            actual_clip+=(self.f.mean[i]*self.g.mean[j]).times(sign)
        return upper,(actual_rho.over(self.n),actual_clip.over(self.n))

    def maximum(self,rho,steps=13):
        if not -SCALE<=rho.lo<=rho.hi<=SCALE:
            raise ValueError("raw correlation outside [-1,1]")
        if rho == ONE or rho == -ONE:
            return (self.endpoint if rho==ONE else -self.endpoint),0
        low_points=[(-ONE,-self.endpoint)]
        high_points=[(ONE,self.endpoint)]
        upper=min(self.endpoint.hi,(rho+(ONE-self.endpoint)).hi)
        left,right=0,LAMBDA_DEN
        tried=set()
        for _ in range(steps):
            k=(left+right)//2
            if k in tried: break
            tried.add(k)
            bound,p=self.probe(k)
            upper=min(upper,(bound+rho.times(k).over(LAMBDA_DEN)).hi)
            if p[0].lo>rho.hi:
                high_points.append(p)
                left=k
            elif p[0].hi<rho.lo:
                low_points.append(p)
                right=k
            else:
                break
        lower=-SCALE
        for x,y in low_points:
            for xx,yy in high_points:
                # Mix actual feasible laws to obtain exactly the requested raw covariance.
                weight=(rho-x).quotient(xx-x)
                lower=max(lower,(y+weight*(yy-y)).lo)
        return Bound(lower,upper),len(tried)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bins",type=int,default=128)
    parser.add_argument("--clip-x",default="1")
    parser.add_argument("--clip-y",default="1")
    parser.add_argument("--rho",nargs="+",default=["0","1/2"])
    args=parser.parse_args()
    model=CouplingBounds(args.bins,rational(args.clip_x),rational(args.clip_y))
    out={}
    for value in args.rho:
        corr=rational(value)
        high,_=model.maximum(corr)
        reflected,_=model.maximum(-corr)
        out[value]={"minimum":(-reflected).decimals(),"maximum":high.decimals()}
    print(json.dumps(out,indent=2))

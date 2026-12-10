"""Exact rational global area enclosure for stereographic projections of a finite S² set."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])


def chart(x,y,sign):
    h = 1+x*x+y*y
    return 2*x/h,2*y/h,sign*(1-x*x-y*y)/h


def hull2(points):
    pts = sorted(set(points))
    if len(pts)<2:
        return pts
    def half(pts):
        out = []
        for p in pts:
            while len(out)>=2:
                a,b = out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])>0:
                    break
                out.pop()
            out.append(p)
        return out
    return half(pts)[:-1]+half(pts[::-1])[:-1]


def zero_area_pole(points):
    """Return a rational zero-area pole for lower-dimensional S² data, else None."""
    pts = list(dict.fromkeys(tuple(map(F,p)) for p in points))
    if any(len(p)!=3 or dot(p,p)!=1 for p in pts):
        raise ValueError("provide exact unit vectors in three dimensions")
    if len(pts)<3:
        return next(s for i in range(3) if (s:=chart(F(i),F(0),1)) not in pts)
    # A line cuts the sphere in at most two distinct points.
    p = pts[0]
    a = cross(sub(pts[1],p),sub(pts[2],p))
    h = dot(a,p)
    if any(dot(a,q)!=h for q in pts):
        return None
    center = tuple(h*x/dot(a,a) for x in a)
    u = sub(p,center)
    w = cross(a,u)
    for m in range(1,len(pts)+2):
        z = tuple(x+m*y for x,y in zip(u,w))
        step = 2*dot(p,z)/dot(z,z)
        s = tuple(x-step*y for x,y in zip(p,z))
        if s not in pts:
            assert dot(s,s)==1 and dot(s,a)==h
            return s
    raise AssertionError("too many distinct chord directions")


def _facets(points):
    found = set()
    output = []
    for i,j,k in combinations(range(len(points)),3):
        a = cross(sub(points[j],points[i]),sub(points[k],points[i]))
        if not any(a):
            continue
        h = dot(a,points[i])
        signs = [dot(a,p)-h for p in points]
        if max(signs)>0 and min(signs)<0:
            continue
        indices = tuple(idx for idx,s in enumerate(signs) if s==0)
        if len(indices)==len(points):
            raise ValueError("coplanar S² input: choose any other pole on its circle for zero area")
        if indices in found:
            continue
        found.add(indices)
        axis = max(range(3),key=lambda t:abs(a[t]))
        flat = {tuple(points[t][b] for b in range(3) if b!=axis):t for t in indices}
        loop = [flat[z] for z in hull2(flat)]
        for j,k in zip(loop[1:],loop[2:]):
            i = loop[0]
            a = cross(sub(points[j],points[i]),sub(points[k],points[i]))
            h = dot(a,points[i])
            if any(dot(a,p)>h for p in points):
                a = tuple(-v for v in a)
                h = -h
            assert all(dot(a,p)<=h for p in points)
            output.append(((i,j,k),a,h))
    if not output:
        raise ValueError("the full-dimensional certificate needs four noncoplanar points")
    return output


def _ints(values):
    den = lcm(*(x.denominator for x in values))
    return tuple(int(v*den) for v in values),den


def _quad(coefficients,sign):
    # (a·s - h)(1+x²+y²) over the signed hemispherical chart.
    (a,b,c,h),den = _ints(coefficients)
    return (sign*c-h,2*a,2*b,-sign*c-h),den


def _bounds(coeff,u,v,d):
    # Exact Taylor enclosure on [(u-1)/d,(u+1)/d] × [(v-1)/d,(v+1)/d].
    c,x,y,k = coeff
    mid = c*d*d+(x*u+y*v)*d+k*(u*u+v*v)
    rad = abs(x*d+2*k*u)+abs(y*d+2*k*v)
    return mid-rad+min(0,2*k),mid+rad+max(0,2*k)


@dataclass
class Result:
    lower: F
    upper: F
    pole: tuple
    boxes: int
    cap_boxes: int
    deepest: int


class Footprint:
    def __init__(self,points):
        self.points = list(dict.fromkeys(tuple(map(F,p)) for p in points))
        if any(len(a)!=3 or dot(a,a)!=1 for a in self.points):
            raise ValueError("provide exact unit vectors in three dimensions")
        self.faces = _facets(self.points)
        n = len(self.points)
        center = tuple(sum(p[i] for p in self.points)/n for i in range(3))
        self.center = center
        # The l1 norm bounds the Euclidean facet-normal norm from above.
        self.radius = min((h-dot(a,center))/sum(map(abs,a)) for _,a,h in self.faces)
        assert self.radius>0
        r2 = dot(center,center)
        scale = 1<<40
        # Smallest grid upper bound; r2<1 since the vertices are distinct.
        while True:
            r = F(isqrt((r2.numerator*scale*scale)//r2.denominator)+1,scale)
            if r<1:
                break
            scale *= 2
        self.center_offset = 2*r/(1-r)
        self.charts = {}
        for sign in (-1,1):
            denom = [_quad((*(-x for x in p),-1),sign) for p in self.points]
            faces = []
            for face,a,h in self.faces:
                coeff,den = _quad((*a,h),sign)
                weight = F(2*prod(denom[i][1] for i in face),den)
                faces.append((face,coeff,weight.numerator,weight.denominator))
            self.charts[sign] = denom,faces

    def area(self,s):
        if dot(s,s)!=1:
            raise ValueError("pole must be a unit vector")
        den = [1-dot(s,p) for p in self.points]
        if min(den)<=0:
            raise ValueError("projection undefined at an input point")
        return sum(2*max(0,dot(a,s)-h)/prod(den[i] for i in face)
                   for face,a,h in self.faces)

    def projected_area(self,s):
        # Independent 2D convex hull of the actual ray-plane intersections.
        axis = max(range(3),key=lambda i:abs(s[i]))
        pts = []
        for p in self.points:
            d = 1-dot(s,p)
            if not d:
                raise ValueError("pole at a sample")
            pts.append(tuple(s[i]+2*(p[i]-s[i])/d for i in range(3) if i!=axis))
        loop = hull2(pts)
        twice = sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(loop,loop[1:]+loop[:1]))
        return abs(twice)/(2*abs(s[axis]))

    def certify(self,pole,tolerance):
        """Certify absolute error about one exact candidate by subdividing the entire sphere."""
        tolerance = F(tolerance)
        if tolerance<=0:
            raise ValueError("tolerance must be positive")
        upper = self.area(pole)
        best = pole
        assert upper==self.projected_area(pole)
        # With a smaller eventual incumbent the initial sublevel cap remains valid.
        cap = 8/((upper/self.radius+self.center_offset)**2+4)
        stack = [(sign,0,0,1) for sign in (-1,1)]
        boxes = cap_boxes = deepest = 0
        finished = upper
        while stack:
            sign,u,v,d = stack.pop()
            boxes += 1
            deepest = max(deepest,d.bit_length()-1)
            denom,faces = self.charts[sign]
            hmin = d*d+max(abs(u)-1,0)**2+max(abs(v)-1,0)**2
            maxima = [_bounds(c,u,v,d)[1] for c,_ in denom]
            if any(vmax*cap.denominator < hmin*scale*cap.numerator
                   for vmax,(_,scale) in zip(maxima,denom)):
                cap_boxes += 1
                continue
            pos,neg = F(0),F(0)
            for face,coef,num,den in faces:
                lo,hi = _bounds(coef,u,v,d)
                if lo>0 or hi<0:
                    div = den*prod(maxima[i] for i in face)
                    if lo>0:
                        pos += F(num*lo*hmin*hmin, div)
                    else:
                        neg += F(-num*hi*hmin*hmin, div)
            lower = max(pos,neg)
            if lower>=upper-tolerance:
                finished = min(lower,finished)
                continue
            if d>=4:
                s = chart(F(u,d),F(v,d),sign)
                if s not in self.points:
                    trial = self.area(s)
                    if trial<upper:
                        upper,best = trial,s
            stack.extend((sign,2*u+du,2*v+dv,2*d) for du,dv in ((-1,-1),(-1,1),(1,-1),(1,1)))
        assert upper==self.projected_area(best) and upper-finished<=tolerance
        return Result(min(upper,finished),upper,best,boxes,cap_boxes,deepest)

"""Rational enclosure for the decimal latitude/longitude specification on a sphere."""
from fractions import Fraction as F
from math import factorial


def atan_interval(x):
    partial = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(22))
    return partial,partial+x**45/45


def pi_interval():
    a,b = atan_interval(F(1,5))
    c,d = atan_interval(F(1,239))
    return 16*a-4*d,16*b-4*c


def coordinate_error(stations,points):
    """One rational bound on the Euclidean discrepancy of each input point."""
    lo,hi = pi_interval()
    ref = F(314159265358979323846,10**20)
    delta_pi = max(abs(lo-ref),abs(hi-ref))
    def trig(deg):
        x = F(str(deg))/180
        y = x*ref
        e = abs(x)*delta_pi+abs(y)**41/factorial(41)
        sin = sum((-1)**j*y**(2*j+1)/factorial(2*j+1) for j in range(20))
        cos = sum((-1)**j*y**(2*j)/factorial(2*j) for j in range(21))
        return sin,cos,e
    errors = []
    for (_,lat,lon),p in zip(stations,points,strict=True):
        sl,cl,e = trig(lat)
        so,co,f = trig(lon)
        approx = cl*co,cl*so,sl
        # |cos(lat)|≤1 and |Taylor trig(lon)|≤1+f.
        errors.append(sum(abs(x-y) for x,y in zip(approx,p))+2*(f+e*(1+f))+e)
    scale = 10**15
    q = max(errors,default=F(0))*scale
    return F(-(-q.numerator//q.denominator),scale)


def transfer(model,result,delta):
    """Global optimal-area enclosure after moving every input by at most delta."""
    from stereo import dot
    assert 0<=delta<model.radius
    def error(m):
        assert m>0
        radius = 2/m
        eta = 2*delta/m
        return 2*len(model.points)*radius*eta+4*eta*eta
    d0 = min(1-dot(result.pole,p) for p in model.points)
    upper = result.upper+error(d0-delta)
    true_depth = 8/((upper/(model.radius-delta)+model.center_offset)**2+4)
    lower = result.lower-error(true_depth-delta)
    grid = 10**15
    return F(max(0,(lower*grid).__floor__()),grid),F((upper*grid).__ceil__(),grid)

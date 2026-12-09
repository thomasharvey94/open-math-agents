"""Rigorous two-exit shooting for y''=y²−x using real Arb Taylor balls."""
from fractions import Fraction as Q
from flint import arb, ctx


CENTERS=("0.9243754874375651183814172898","-3.7919905994578783505593865666")
RADIUS=Q(5,10**28)
STEP=Q(1,8)
DEGREE=112


def ball(q):
    q=Q(q)
    return arb(q.numerator)/q.denominator


def horner(coefficients,h):
    value=arb(0)
    for coefficient in reversed(coefficients):
        value=value*h+coefficient
    return value


def step(u,v,x,degree):
    """Endpoint and complete segment enclosure, with a geometric analytic tail."""
    h=ball(STEP)
    coefficients=[u,v]
    for k in range(degree-1):
        pair=sum(coefficients[i]*coefficients[k-i] for i in range((k+1)//2))
        total=2*pair
        if k%2==0:
            total+=coefficients[k//2]**2
        if k==0:
            total-=x
        elif k==1:
            total-=1
        coefficients.append(total/((k+1)*(k+2)))
    # |c_n| ≤ 16*2^n. After the first four coefficients the recurrence
    # gives a convolution bound (k+1)*16²*2^k/((k+1)*(k+2)).
    for n in range(4):
        if not abs(coefficients[n]) <= 16*2**n:
            raise ArithmeticError("Taylor majorant unavailable on this step")
    z=2*h
    tail=16*z**(degree+1)/(1-z)
    dtail=32*z**degree*((degree+1)-degree*z)/(1-z)**2
    err,derr=arb(0,tail.abs_upper()),arb(0,dtail.abs_upper())
    uu=horner(coefficients,h)+err
    vv=horner([j*coefficients[j] for j in range(1,len(coefficients))],h)+derr
    segment=horner(coefficients,arb(0).union(h))+err
    return uu,vv,segment


def enter(slope,degree):
    u,v=arb(0),slope
    for j in range(int(8/STEP)):
        u,v,_=step(u,v,ball(j*STEP),degree)
    offset=u-arb(8).sqrt()
    if not abs(offset)<1:
        raise ArithmeticError("entry into the open tube failed")
    return u,v,offset


def exit_face(slope,degree,xmax):
    u,v,_=enter(slope,degree)
    above_lower=below_upper=True
    for j in range(int(8/STEP),int(xmax/STEP)):
        x=ball(j*STEP)
        u,v,segment=step(u,v,x,degree)
        right=ball((j+1)*STEP)
        path=segment-x.union(right).sqrt()
        above_lower=above_lower and bool(path>-1)
        below_upper=below_upper and bool(path<1)
        offset=u-right.sqrt()
        if above_lower and offset>1:
            return "upper",(j+1)*STEP,offset
        if below_upper and offset< -1:
            return "lower",(j+1)*STEP,offset
        if not (above_lower or below_upper):
            raise ArithmeticError("failed to exclude an opposite earlier exit")
    raise ArithmeticError("no certified exit before cutoff")


def check(center,radius=RADIUS,degree=DEGREE,xmax=55):
    if degree<3 or radius<=0 or xmax<=8:
        raise ValueError("invalid Taylor degree, slope radius or integration cutoff")
    c=Q(center)
    lo,hi=c-radius,c+radius
    left,right=ball(lo),ball(hi)
    _,_,entry=enter(left.union(right),degree)
    a,x1,z1=exit_face(left,degree,xmax)
    b,x2,z2=exit_face(right,degree,xmax)
    if a==b:
        raise ArithmeticError("slope interval needs opposite exits")
    print("slope bracket",lo,hi,"width",2*radius,"entry offset at 8",entry.str(8))
    print("left",a,"at",x1,"offset",z1.str(12),"right",b,"at",x2,"offset",z2.str(12))


if __name__=="__main__":
    with ctx.workprec(280):
        for center in CENTERS:
            check(center)

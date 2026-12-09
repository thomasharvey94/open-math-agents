"""Generate higher-precision shooting guesses. certify.py independently checks the brackets."""
import argparse
from fractions import Fraction
from math import ceil
from flint import arb,ctx
from certify import ball,check


def far_value(x):
    # A finite asymptotic prediction is used only for proposing a slope.
    coeff=[arb(1)]
    for n in range(7):
        power=arb(1-5*n)/2
        nonlinear=sum(coeff[i]*coeff[n+1-i] for i in range(1,n+1))
        coeff.append((coeff[n]*power*(power-1)-nonlinear)/2)
    return x.sqrt()*sum(c/(x**(5*i)).sqrt() for i,c in enumerate(coeff))


def endpoint(slope,xend,degree):
    # Integrate y and the slope derivative. Keep midpoint guesses here; only
    # the independent full interval trajectory replay is used as evidence.
    h=arb(1)/8
    y,v=arb(0),slope
    w,d=arb(0),arb(1)
    for j in range(8*xend):
        x=j*h
        a,b=[y,v],[w,d]
        for k in range(degree-1):
            conv=2*sum(a[i]*a[k-i] for i in range((k+1)//2))
            if k%2==0:
                conv+=a[k//2]**2
            if k==0:
                conv-=x
            if k==1:
                conv-=1
            denom=(k+1)*(k+2)
            a.append((conv/denom).mid())
            b.append((2*sum(a[i]*b[k-i] for i in range(k+1))/denom).mid())
        ynew=vnew=wnew=dnew=arb(0)
        for k in reversed(range(degree+1)):
            if k:
                vnew=vnew*h+k*a[k]
                dnew=dnew*h+k*b[k]
            ynew=ynew*h+a[k]
            wnew=wnew*h+b[k]
        y,v,w,d=[a.mid() for a in (ynew,vnew,wnew,dnew)]
        if not abs(y)<20:
            raise ArithmeticError("guess left the search region")
    return y,w


def propose(seed,places):
    degree=max(40,ceil(1.1*places)+20)
    stop=ceil(((places+10)*2.302585/1.11)**.8)+2
    target_list=list(range(6,stop,2))+[stop]
    guess=arb(seed)
    for end in target_list:
        target=far_value(arb(end))
        for _ in range(8):
            y,w=endpoint(guess,end,degree)
            correction=(y-target)/w
            guess=(guess-correction).mid()
            if abs(y-target)<arb("1e-10"):
                break
        else:
            raise ArithmeticError("Newton search did not settle")
    scale=10**(places+1)
    numerator=int((guess*scale).mid().floor().unique_fmpz())
    return Fraction(numerator,scale)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--places",type=int,default=35)
    args=p.parse_args()
    if args.places<16:
        raise ValueError("use at least sixteen decimal places")
    with ctx.workprec(8*args.places+120):
        for seed in ("0.924376","-3.79199"):
            center=propose(seed,args.places)
            radius=Fraction(5,10**(args.places+1))
            print("proposed",center,"checking independently",flush=True)
            check(center,radius,degree=3*args.places+48,xmax=2*args.places+35)

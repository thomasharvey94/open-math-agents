"""Independent direct-integrand checks and a second ball evaluation of the reduced formula."""
from fractions import Fraction
from math import comb, factorial
from time import perf_counter
import mpmath as mp
from flint import arb, ctx
from moments import ball, compute, direct


CASES=[
    (0,0,"1","0"), (0,0,"1","1"), (4,2,"1/4","9/10"),
    (2,1,"1/10","6/5"), (7,0,"3","2"), (8,4,"1/10000","1"),
    (12,3,"1000","1001/1000"), (16,8,"1/20","1/10000"),
    (24,15,"1/1000","1000001/1000000"), (48,8,"10","1/1000"),
]


def independent(m,ell,epsilon,alpha,precision):
    """Evaluate each weighted gamma integral with separate Arb U, M or gamma formulas."""
    q=Fraction(alpha)
    with ctx.workprec(precision):
        e,a=ball(Fraction(epsilon)),ball(q)
        p=arb(ell)+arb(1)/2
        base=e.exp()*e.gamma_upper(p+1)/e**p
        if q==0:
            return arb(0),arb(0)
        if q==1:
            return base/(m+1),arb(0)
        h=ball(abs(1-q))
        c=e/h
        pos=neg=arb(0)
        for j in range(m+1):
            if q<1:
                pos += a**j*c**(j+1)*c.hypgeom_u(j+1,j+p+2)
            else:
                beta=arb(factorial(j))*(p+1).gamma()/(p+j+2).gamma()
                positive=c**(j+1)*beta*(-c).hypgeom_1f1(j+1,j+p+2)
                tail=(-c).exp()/c**p*sum(comb(j,k)*c**(j-k)*(p+k+1).gamma()
                                         for k in range(j+1))
                pos+=a**j*positive/factorial(j)
                neg+=a**j*tail/factorial(j)
        return ((base+(1 if q>1 else -1)*h*pos)/(m+1),
                (-1)**(ell+1)*h*neg/(m+1))


def original(m,ell,epsilon,alpha):
    """Integrate the original outer integrand using the Tricomi function."""
    def mpq(s):
        q=Fraction(s)
        return mp.mpf(q.numerator)/q.denominator
    with mp.workdps(44):
        a,e=mpq(alpha),mpq(epsilon)
        b=m+2
        p=ell+mp.mpf(".5")
        def integrand(t):
            if t==1:
                return mp.mpf(1)
            c=e/(1-t)
            return t**m*c**b*mp.hyperu(b,b+p+1,c)
        intervals=[0,1,a] if a>1 else [0,a]
        return mp.quadgl(integrand,intervals,maxdegree=8)


def main():
    mp.mp.dps=45
    for i,(m,l,e,a) in enumerate(CASES):
        begin=perf_counter()
        v=compute(m,l,e,a,bits=90)
        elapsed=perf_counter()-begin
        x,y=independent(m,l,e,a,max(320,2*v.precision))
        if not (v.real.overlaps(x) and v.imag_upper.overlaps(y)):
            raise AssertionError(("independent formula mismatch",m,l,e,a))
        if not all(t.is_zero() or t.rel_accuracy_bits()>=75 for t in (x,y)):
            raise AssertionError(("wide comparison enclosure",m,l,e,a))
        print(m,l,e,a,"real",v.real.str(14),"imag",v.imag_upper.str(12),
              "bits",v.precision,"ms",round(1000*elapsed,2),flush=True)
        if 1<=i<=4:
            ref=original(m,l,e,a)
            target=mp.mpc(v.real.mid().str(39,radius=False),v.imag_upper.mid().str(39,radius=False))
            if abs(ref-target)>mp.mpf("2e-25")*max(1,abs(ref)):
                raise AssertionError(("original integrand mismatch",m,l,e,a,ref,target))
    for m,l in [(0,0),(3,1),(8,3)]:
        for q in ["-5","-1/1000000000","0","1/10","2"]:
            v=direct(m,l,q,bits=95)
            z=mp.mpf(Fraction(q).numerator)/Fraction(q).denominator
            ref=mp.hyp2f0(-l-mp.mpf(".5"),m+2,z)
            target=mp.mpc(v.real.mid().str(39,radius=False),v.imag_upper.mid().str(39,radius=False))
            assert abs(ref-target)<mp.mpf("1e-27")*max(1,abs(ref))
    print("All reduced balls overlap, four direct outer integrals and fifteen point values agree.")


if __name__=="__main__":
    main()

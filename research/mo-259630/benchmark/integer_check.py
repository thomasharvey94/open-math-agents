"""Independent two-exit certificate. Only Python integers and rational input are required."""
from fractions import Fraction
from math import isqrt


class Solver:
    def __init__(self,bits=280,degree=112):
        if type(bits) is not int or bits<2 or type(degree) is not int or degree<3:
            raise ValueError("at least two fractional bits and three Taylor degrees required")
        self.scale=1<<bits
        self.degree=degree
        # Fixed step 1/8 and analytic convergence disk radius 1/2.
        q=Fraction(1,4)
        self.yerr=self.enclose(16*q**(degree+1)/(1-q))[1]
        self.verr=self.enclose(32*q**degree*((degree+1)-degree*q)/(1-q)**2)[1]

    def enclose(self,r):
        n=r.numerator*self.scale
        return n//r.denominator,-((-n)//r.denominator)

    def origin_step(self,u,v,j,keep_path):
        sc=self.scale
        c=[u,v]
        for k in range(self.degree-1):
            lo=hi=0
            for i in range((k+1)//2):
                a,b=c[i]
                d,e=c[k-i]
                products=(a*d,a*e,b*d,b*e)
                lo+=2*min(products)
                hi+=2*max(products)
            if k%2==0:
                a,b=c[k//2]
                lo+=0 if a<=0<=b else min(a*a,b*b)
                hi+=max(a*a,b*b)
            forcing=j*sc*sc//8 if k==0 else sc*sc if k==1 else 0
            denom=(k+1)*(k+2)*sc
            c.append(((lo-forcing)//denom,-((forcing-hi)//denom)))
        if any(max(-a,b)>16*(1<<k)*sc for k,(a,b) in enumerate(c[:4])):
            raise ArithmeticError("majorant failure")
        yl=yu=vl=vu=pl=pu=0
        for k in reversed(range(len(c))):
            a,b=c[k]
            yl,yu=a+yl//8,b-((-yu)//8)
            if keep_path:
                pl,pu=a+min(0,pl)//8,b-((-max(0,pu))//8)
            if k:
                vl,vu=k*a+vl//8,k*b-((-vu)//8)
        return ((yl-self.yerr,yu+self.yerr),(vl-self.verr,vu+self.verr),
                (pl-self.yerr,pu+self.yerr))

    def sqrt_range(self,j):
        # Enclose sqrt(x) for x between j/8 and (j+1)/8.
        sc=self.scale
        return isqrt(j*sc*sc//8),isqrt((j+1)*sc*sc//8)+1

    def enter(self,slope):
        u,v=(0,0),slope
        for j in range(64):
            u,v,_=self.origin_step(u,v,j,False)
        root=isqrt(8*self.scale*self.scale)
        if not (u[0]>root+1-self.scale and u[1]<root+self.scale):
            raise ArithmeticError("initial family not certified inside tube")
        return u,v

    def exit(self,slope,xmax):
        u,v=self.enter(slope)
        avoids_lower=avoids_upper=True
        for j in range(64,8*xmax):
            u,v,path=self.origin_step(u,v,j,True)
            l,r=self.sqrt_range(j)
            avoids_lower=avoids_lower and path[0]>r-self.scale
            avoids_upper=avoids_upper and path[1]<l+self.scale
            if avoids_lower and u[0]>r+self.scale:
                return 1,Fraction(j+1,8)
            if avoids_upper and u[1]<(r-1)-self.scale:
                return -1,Fraction(j+1,8)
            if not (avoids_lower or avoids_upper):
                raise ArithmeticError("cannot exclude opposite earlier exit")
        raise ArithmeticError("no exit verified")

    def run(self,left,right,xmax=55):
        if not left<right or xmax<=8:
            raise ValueError("expected an ordered trial interval and cutoff above 8")
        left,right=self.enclose(left),self.enclose(right)
        self.enter((left[0],right[1]))
        before,after=self.exit(left,xmax),self.exit(right,xmax)
        if before[0]*after[0]!=-1:
            raise ArithmeticError("same exit face")
        return before,after


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true",help="verify both width-10^-80 brackets")
    args=parser.parse_args()
    if args.extended:
        solver=Solver(bits=760,degree=288)
        centers=("0.924375487437565118381417289812912467018695890072440146317332845475384912777567758",
                 "-3.791990599457878350559386566582613036575160724937856036269621120992824767661375914")
        h=Fraction(5,10**81)
    else:
        solver=Solver()
        centers=("0.9243754874375651183814172898","-3.7919905994578783505593865666")
        h=Fraction(5,10**28)
    for center in centers:
        c=Fraction(center)
        print(center,"radius",h,"certified endpoint exits",solver.run(c-h,c+h,xmax=75),flush=True)

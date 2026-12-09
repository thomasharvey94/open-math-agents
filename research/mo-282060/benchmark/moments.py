"""Certified Borel lateral fluid moments using real Arb arithmetic and finite recurrences."""
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from flint import arb, ctx


@dataclass
class Value:
    real: arb
    imag_upper: arb
    precision: int


def positive_kernel(scale, ell):
    """Integral of exp(-s) (1+s/scale)^(ell+1/2), for scale>0."""
    value = (arb.pi()*scale).sqrt()*scale.exp()*scale.sqrt().erfc()
    for k in range(ell+1):
        value = 1 + (2*k+1)*value/(2*scale)
    return value


def cut_kernel(scale, ell):
    """Real magnitude below s=scale and imaginary magnitude above it."""
    real = (arb.pi()*scale).sqrt()*(-scale).exp()*scale.sqrt().erfi()
    for k in range(ell+1):
        real = 1 - (2*k+1)*real/(2*scale)
    p = arb(ell) + arb(1)/2
    tail = (-scale).exp()*(p+1).gamma()/scale**p
    return real, tail


def kernel_moments(m, ell, scale, base, cut=False, tail=False):
    """Generate the jth exponentially weighted moment for j from zero to m."""
    p = arb(ell) + arb(1)/2
    sign = -1 if cut else 1
    previous = arb(0)
    current = base
    yield current
    for j in range(m):
        following = (j+p+1-sign*scale)*current + j*sign*scale*previous
        if j == 0 and not tail:
            following += sign*scale
        previous, current = current, following
        yield current


def weighted_moments(m, alpha, ell, scale, base, cut=False, tail=False):
    return sum((alpha**j/factorial(j))*v for j,v in
               enumerate(kernel_moments(m,ell,scale,base,cut,tail)))


def rational(value):
    if isinstance(value,float):
        raise TypeError("supply the intended exact rational input as a string, integer or Fraction")
    return Fraction(value)


def ball(q):
    return arb(q.numerator)/q.denominator


def precisions(bits,limit):
    used=min(bits+32,limit)
    while True:
        yield used
        if used==limit:
            return
        used=min(2*used,limit)


def direct(m, ell, z, bits=80, max_precision=65536):
    """Compute 2F0(-ell-1/2,m+2;z) itself, with the upper lateral value on its cut."""
    z = rational(z)
    if any(type(i) is not int or i<0 for i in (m,ell)) or bits<2 or max_precision<bits:
        raise ValueError("invalid indices or precision")
    order = m+1
    for precision in precisions(bits,max_precision):
        with ctx.workprec(precision):
            if z == 0:
                return Value(arb(1),arb(0),precision)
            c = ball(1/abs(z))
            if z<0:
                # Taylor remainder under the gamma integral is bounded by the
                # first omitted term when k>p and the power's argument is ≥1.
                p = arb(ell)+arb(1)/2
                term = arb(1)
                partial = arb(1)
                for k in range(1, min(256,ell+bits+16)+1):
                    new = term*(k-1-p)*(m+1+k)*ball(z)/k
                    if k>=ell+1:
                        enclosure=partial+arb(0,new.abs_upper())
                        if enclosure.rel_accuracy_bits()>=bits:
                            return Value(enclosure,arb(0),precision)
                        if new.abs_lower()>term.abs_upper() and k>ell+2:
                            break
                    partial += new
                    term = new
                base = positive_kernel(c,ell)
                real = list(kernel_moments(order,ell,c,base))[-1]/factorial(order)
                imag = arb(0)
            else:
                base, tail = cut_kernel(c,ell)
                real = list(kernel_moments(order,ell,c,base,cut=True))[-1]/factorial(order)
                imag = ((-1)**(ell+1)/arb(factorial(order))
                        *list(kernel_moments(order,ell,c,tail,cut=True,tail=True))[-1])
            if all(x.is_zero() or x.rel_accuracy_bits()>=bits for x in (real,imag)):
                return Value(real,imag,precision)
    raise ArithmeticError("precision limit reached before certifying the direct value")


def compute(m, ell, epsilon, alpha, bits=80, max_precision=65536):
    """Return certified balls for the upper lateral convention in z=(t-1)/epsilon.

    The lower lateral result is its complex conjugate. Each nonzero component
    independently meets the requested relative accuracy, including tiny jumps.
    """
    epsilon, alpha = map(rational,(epsilon,alpha))
    if type(m) is not int or type(ell) is not int or min(m,ell)<0:
        raise ValueError("nonnegative integer moment indices required")
    if epsilon<=0 or alpha<0 or bits<2 or max_precision<bits:
        raise ValueError("expected positive epsilon, nonnegative alpha and a valid precision budget")
    for precision in precisions(bits,max_precision):
        with ctx.workprec(precision):
            e, a = ball(epsilon), ball(alpha)
            real = arb(0)
            imag = arb(0)
            if alpha:
                base = positive_kernel(e,ell)
                if alpha == 1:
                    real = base/(m+1)
                elif alpha < 1:
                    k = ball(1-alpha)
                    c = e/k
                    correction = weighted_moments(m,a,ell,c,positive_kernel(c,ell))
                    real = (base-k*correction)/(m+1)
                else:
                    h = ball(alpha-1)
                    c = e/h
                    finite,tail = cut_kernel(c,ell)
                    real = (base+h*weighted_moments(m,a,ell,c,finite,cut=True))/(m+1)
                    imag = ((-1)**(ell+1)*h/(m+1)
                            *weighted_moments(m,a,ell,c,tail,cut=True,tail=True))
            if all(component.is_zero() or component.rel_accuracy_bits()>=bits
                   for component in (real,imag)):
                return Value(real,imag,precision)
    raise ArithmeticError("precision limit reached before certifying both components")


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m",type=int)
    parser.add_argument("ell",type=int)
    parser.add_argument("epsilon")
    parser.add_argument("alpha")
    parser.add_argument("--bits",type=int,default=80)
    args=parser.parse_args()
    value=compute(args.m,args.ell,args.epsilon,args.alpha,args.bits)
    places=int(args.bits*.30103)+3
    print("real",value.real.str(places))
    print("imaginary (upper z limit)",value.imag_upper.str(places))
    print("working precision",value.precision,"bits")

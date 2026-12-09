"""Rigorous fixed-covariance endpoints near perfect correlation."""
from scipy.special import ndtri
from intervals import Bound, ZERO, ONE, SCALE, density_cdf
from transport import GRID, rational
import math


def plateau(t, bins=4):
    """Return sufficient raw correlations for both limiting clipping equalities."""
    if t.lo < 0 or t.hi > 6*SCALE or not 2 <= bins <= 128:
        raise ValueError("expected threshold 0..6 and 2..128 conditional bins")
    d,F=density_cdf(t)
    mass=ONE-F
    inside_energy=F-t*d
    clipped_second=inside_energy+t*t*mass
    # Reflecting signs only in the interior reaches this correlation at full loss.
    min_for_full_loss=ONE-inside_energy.times(2)
    dens=[d]
    for i in range(1,bins):
        prob=F+mass.times(i).over(bins)
        guess=math.floor(float(-ndtri((1-(prob.lo+prob.hi)/(2*SCALE))/2))*GRID)
        for span in (3,30,300,3000,30000,300000):
            a=Bound.fraction(max(0,guess-span),GRID)
            b=Bound.fraction(guess+span+1,GRID)
            da,fa=density_cdf(a)
            db,fb=density_cdf(b)
            if fa.hi <= prob.lo and fb.lo >= prob.hi:
                dens.append(Bound(db.lo,da.hi))
                break
        else:
            raise ArithmeticError("could not enclose conditional tail quantile")
    dens.append(ZERO)
    means=[(a-b).times(bins).quotient(mass) for a,b in zip(dens,dens[1:])]
    min_witness_for_max=(inside_energy+
                         mass*sum((x*y for x,y in zip(means,reversed(means))),ZERO).over(bins))
    return min_for_full_loss,min_witness_for_max,clipped_second


if __name__=="__main__":
    lower,upper,second=plateau(rational("1"))
    rho=rational("9/10")
    assert max(lower.hi,upper.hi)<rho.lo
    print("Raw correlation above which the lower endpoint is attained:",lower.decimals(10))
    print("Four-bin sufficient correlation for the upper endpoint:",upper.decimals(10))
    print("Minimum at rho=0.9:",(rho-(ONE-second)).decimals(10))
    print("Maximum at rho=0.9:",second.decimals(10))

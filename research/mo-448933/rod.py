"""Four-atom diffusion-field posterior and certified sensor-likelihood replay."""
from fractions import Fraction as F
from itertools import product


STATES = tuple(product((-1, 1), repeat=2))
SENSORS = (F(3,16), F(11,16))
NOISE_SD = F(1,20)


def field(z, modes):
    a, b = z
    return tuple(1 + F(3,10)*a*f + (F(2,25)*b*g if modes == 2 else 0)
                 for f,g in ((1,1),(1,-1),(-1,1),(-1,-1)))


def predict(z, modes):
    conductivity = field(z, modes)
    resistances = [1/(4*a) for a in conductivity]
    flux = 1 / sum(resistances)
    nodal = [F(1)]
    for resistance in resistances:
        nodal.append(nodal[-1] - flux*resistance)
    assert nodal[-1] == 0
    assert all(conductivity[k]*(nodal[k]-nodal[k+1]) == flux/4 for k in range(4))
    def read(x):
        j = int(x*4)
        t = 4*x-j
        return (1-t)*nodal[j]+t*nodal[j+1]
    return tuple(read(x) for x in SENSORS)


def potential(prediction, data):
    a,b = (p-y for p,y in zip(prediction,data))
    # Noise covariance σ² [[1,1/2],[1/2,1]].
    return (a*a-a*b+b*b) * 2/(3*NOISE_SD**2)


def exp_minus(x):
    """Enclose exp(-x) by alternating Taylor bounds and exact squaring."""
    assert x >= 0
    divisions = 0
    while x > F(1,2):
        x /= 2
        divisions += 1
    term = total = F(1)
    for j in range(1, 16):
        term *= -x/j
        total += term
    lo, hi = total, total + term*(-x/16)
    for _ in range(divisions):
        lo,hi = lo**2,hi**2
    return lo,hi


def posterior(potentials):
    offset = min(potentials)
    weights = [exp_minus(x-offset) for x in potentials]
    lower, upper = map(sum,zip(*weights))
    return [(a/upper, b/lower) for a,b in weights]


def probability(intervals, event):
    return tuple(map(sum, zip(*(i for i,z in zip(intervals,STATES) if event(z)))))


def bracket(interval, places=7):
    scale = 10**places
    return tuple(z/scale for z in ((interval[0]*scale).__floor__(),
                                   (interval[1]*scale).__ceil__()))


def verify():
    synthetic = predict((1,-1), 2)
    data = (synthetic[0] + F(1,50), synthetic[1] - F(1,40))
    phis = [[potential(predict(z, modes),data) for z in STATES] for modes in (1,2)]
    coarse, full = map(posterior,phis)
    coarse_event = probability(coarse, lambda z:z[0]==1)
    full_event = probability(full, lambda z:z[0]==1)
    # The omitted sign divides each coarse atom into two equally likely copies.
    assert coarse[0] == coarse[1] and coarse[2] == coarse[3]
    assert len({field(z,2) for z in STATES}) == 4
    assert {field(z,2) for z in STATES}.isdisjoint({field(z,1) for z in STATES})
    # Sharp universal TV bound from the oscillation of the log-likelihood error.
    delta = [u-v for u,v in zip(*phis)]
    osc = max(delta)-min(delta)
    e_lo,e_hi = exp_minus(osc/2)
    ceiling = ((1-e_hi)/(1+e_hi),(1-e_lo)/(1+e_lo))
    # TV of the actual coefficient-space posteriors, enclosing each absolute gap.
    variation_low = variation_high = 0
    for (a,b),(c,d) in zip(coarse,full):
        variation_low += max(a-d,c-b,0)/2
        variation_high += max(abs(a-d),abs(b-c))/2
    assert variation_high < ceiling[0]
    print("Off-node readings:", tuple(round(float(x),8) for x in data))
    assert full_event[1] < F(97,100) < coarse_event[0]
    print("P(mean left-half conductivity = 1.3), two modes:", bracket(full_event))
    print("Same event, one mode:", bracket(coarse_event))
    print("Coefficient-space total variation:", bracket((variation_low,variation_high)))
    print("Sharp range-only ceiling on that variation:", bracket(ceiling))
    print("Total variation between physical field laws: 1 (disjoint supports)")


if __name__ == "__main__":
    verify()

"""Exact rational risk enclosure for four unit-gain readings of one bounded coefficient."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import json


def atan_bounds(x, terms=12):
    total = sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(terms))
    other = total + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(total, other), max(total, other)


def density_bounds(k, extent, readings):
    """Scale the N(0, 1/readings) density at j/k into enclosing integer arrays."""
    one = 10**36
    scale = 10**12
    al, ah = atan_bounds(F(1, 5))
    bl, bh = atan_bounds(F(1, 239))
    pil, pih = 16*al-4*bh, 16*ah-4*bl
    c0 = isqrt((F(readings*scale**2,2)/pih).__floor__())
    c1 = 1 + isqrt((F(readings*scale**2,2)/pil).__floor__())
    assert F(c0, scale)**2*pih <= F(readings,2) <= F(c1, scale)**2*pil
    x = F(readings, 2*k*k)
    assert x <= 1
    # Four and five terms of the alternating series bracket exp(-x).
    hi = 1-x+x*x/2-x**3/6+x**4/24
    lo = hi-x**5/120
    fl = (one*lo).__floor__()
    fh = (one*hi).__ceil__()
    def up(a,b):
        return (a*b+one-1)//one
    stepl, steph = fl*fl//one, up(fh,fh)
    el = eh = one
    left, right = [], []
    for _ in range(extent+1):
        left.append(c0*el//one)
        right.append((c1*eh+one-1)//one)
        el, eh = el*fl//one, up(eh,fh)
        fl, fh = fl*stepl//one, up(fh,steph)
    return left, right, scale


@lru_cache(maxsize=2)
def table(readings=4):
    k, action_scale = 500, 100000
    low, high, scale = density_bounds(k, 6*k, readings)
    cells = range(-5*k, 5*k)
    states = [-k, 0, k]
    weights = [2898, 4204, 2898]
    def lower_density(t,j):
        return low[max(abs(j-t), abs(j+1-t))]

    # Pointwise Bayes lower bound using a subdensity constant over each cell.
    # The deployment rule uses posterior means of the same rational subdensities.
    actions = []
    lower = 0
    for j in cells:
        left, centre, right = [w*lower_density(t,j) for t,w in zip(states,weights)]
        total = left+centre+right
        if total:
            lower += left+right-((right-left)**2+total-1)//total
            actions.append((right-left)*action_scale//total)
        else:
            actions.append(-action_scale if j < 0 else action_scale)
    lower = F(lower, sum(weights)*scale*k)
    return k, action_scale, tuple(actions), lower, tuple(high), scale


def reconstruct(readings):
    """Return the certified scalar estimate from four independent unit-gain readings."""
    values = tuple(map(F, readings))
    if len(values) != 4:
        raise ValueError("Four unit-gain readings are required.")
    k, action_scale, actions, _, _, _ = table()
    cell = (sum(values)*k/4).__floor__()
    if cell < -5*k:
        return F(-1)
    if cell >= 5*k:
        return F(1)
    return F(actions[cell+5*k], action_scale)


def certificate():
    k, action_scale, actions, lower, high, scale = table()
    cells, mesh = range(-5*k,5*k), 100
    def upper_density(t,j):
        return high[min(abs(j-t), abs(j+1-t))]

    # Risk at all parameter grid nodes, with every observation probability
    # rounded up. Each node is a cell edge, so the nearest edge is the maximum.
    maxrisk = 0
    for i in range(-mesh,mesh+1):
        t = i*(k//mesh)
        maxrisk = max(maxrisk, sum(upper_density(t,j)*(a*mesh-i*action_scale)**2
                                   for j,a in zip(cells,actions)))
    grid_upper = F(maxrisk, scale*k*(mesh*action_scale)**2)
    # For |x|<=1 and bounded actions, |R''|<=2+8 sqrt(m)+8m at m=4.
    interpolation = F(50, 8*mesh**2)
    tail = F(8, 2**32)   # 4 P(|Z|>=8) <= 8 exp(-32)
    upper = grid_upper+interpolation+tail
    assert F(160,1000) < lower < upper < F(163,1000) < F(1,5)
    three_lower = table(3)[3]
    assert upper < F(17,100) < three_lower
    return {"readings":4,"signal_dimension":1,"linear_minimax":"1/5",
            "unrestricted_lower_exact":str(lower),"unrestricted_upper_exact":str(upper),
            "unrestricted_enclosure":[float(lower),float(upper)],
            "three_reading_lower_exact":str(three_lower),
            "minimum_readings_for_at_most_0.17":4}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--readings",nargs=4,help="Estimate one coefficient from four readings.")
    args = parser.parse_args()
    if args.readings is None:
        print(json.dumps(certificate(),indent=2))
    else:
        result = reconstruct(args.readings)
        print(json.dumps({"estimate":str(result),"decimal":float(result)}))

"""Find the lowest grid-rated link survival that can meet a network service target."""
import argparse
from fractions import Fraction

from lifetime import SMALL
from planner import EDGES, layouts


def minimum_rating(sites, target, divisions=1_000_000):
    """Return the qualifying grid tick, best layouts, and exact scores on both sides."""
    target = Fraction(target)
    if sites < 1 or divisions < 1 or not 0 <= target <= 1:
        raise ValueError("Use positive sites and grid divisions, and a target in [0,1].")
    m = sites + 5
    if sites == 1:
        return 0, [None], None, Fraction(1)
    rows = SMALL[m] if m < 15 else layouts(m)
    denominator = divisions**m

    def values(tick):
        # Use a common integer denominator for every candidate and both sides of the comparison.
        weights = [tick**(m-k) * (divisions-tick)**k for k in range(7)]
        return [sum(c*w for c,w in zip(counts,weights)) for _,counts in rows]

    def meets(tick):
        return max(values(tick)) * target.denominator >= target.numerator * denominator

    lo, hi = -1, divisions
    while hi-lo > 1:
        mid = (lo+hi)//2
        if meets(mid):
            hi = mid
        else:
            lo = mid
    scores = values(hi)
    best_score = max(scores)
    below = Fraction(max(values(lo)),denominator) if lo >= 0 else None
    achieved = Fraction(best_score,denominator)
    assert (below is None or below < target) and target <= achieved
    return hi,[mask for (mask,_),v in zip(rows,scores) if v == best_score],below,achieved


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sites",type=int)
    parser.add_argument("target",type=Fraction, help="Required probability that every site stays connected")
    parser.add_argument("--divisions",type=int,default=1_000_000,help="Number of equal intervals from 0 to 1")
    args = parser.parse_args()
    try:
        tick,masks,below,achieved = minimum_rating(args.sites,args.target,args.divisions)
    except ValueError as err:
        parser.error(str(err))
    print(f"Minimum unit survival rating: {tick}/{args.divisions} ({tick/args.divisions:.9%})")
    if below is not None:
        print(f"Best all-site availability one rating lower: {float(below):.12%}")
    print(f"Best all-site availability at this rating: {float(achieved):.12%}")
    for mask in masks:
        if isinstance(mask,int):
            print("Long corridors:",[pair for j,pair in enumerate(EDGES) if mask & (1<<j)])
        elif mask is not None:
            print("Six-site reference design:",mask)

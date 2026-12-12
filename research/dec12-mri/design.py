"""Certify the best extra MRI lines for one family of two-mark swap tests.

Angles are integer multiples of pi/32. Half angles and integer square roots
give enclosures. All decisions use integer comparisons. No scientific packages.
"""
import argparse
from functools import lru_cache
import json
from itertools import combinations
from math import isqrt
from pathlib import Path

S = 10**18
DOMAIN = tuple(range(1, 32, 2))
TARGET = Path(__file__).resolve().parent / "design.json"


def reduced(x):
    return min(x % 64, (-x) % 64)


def ceil_sqrt(x):
    r = isqrt(x)
    return r + int(r*r < x)


@lru_cache(None)
def cosine(k):
    """Return lower and upper integers for S * cos(2*pi*k/64)."""
    j = reduced(k)
    if j == 0:
        return S, S
    if j == 16:
        return 0, 0
    if j == 32:
        return -S, -S
    if j > 16:
        lo, hi = cosine(32-j)
        return -hi, -lo
    lo, hi = cosine(2*j)
    return isqrt(S*(S+lo)//2), ceil_sqrt((S*(S+hi)+1)//2)


@lru_cache(None)
def score(k, d):
    """Return bounds on 8*S times the squared L2 line difference."""
    lo, hi = cosine(k*d)
    return S-hi, S-lo


def worst(lines):
    values = []
    for d in range(1, 32):
        parts = [score(k, d) for k in lines]
        values.append((sum(p[0] for p in parts), sum(p[1] for p in parts)))
    return min(p[0] for p in values), min(p[1] for p in values)


def gap_interval(bounds):
    """Outward rounded scaled distance. Bounds were scaled by 8*S."""
    lo, hi = bounds
    return [isqrt(lo*S//8), ceil_sqrt((hi*S+7)//8)]


def optimize(size):
    if size not in (1, 2, 3, 4):
        raise ValueError("Choose one through four distinct nonconjugate lines.")
    candidates = {ks: worst(ks) for ks in combinations(DOMAIN, size)}
    best = max(v[0] for v in candidates.values())
    representative = min(lines for lines, (_, hi) in candidates.items() if hi >= best)
    # Odd multipliers permute d=1..31 after reflection d -> 64-d.
    # Every orbit member therefore has exactly the same worst separation.
    orbit = {tuple(sorted(reduced(r*k) for k in representative)) for r in range(1,64,2)}
    losers = [hi for ks, (_, hi) in candidates.items() if ks not in orbit]
    threshold = candidates[representative][0]
    if losers and max(losers) >= threshold:
        raise ArithmeticError("Insufficient precision for comparison")
    if not orbit.issubset(candidates):
        raise ArithmeticError("Orbit escaped the menu")
    return dict(size=size, count=len(candidates), lines=list(representative),
                optimal_sets=[list(ks) for ks in sorted(orbit)],
                best_gap_scaled=gap_interval(candidates[representative]),
                nearby_lines=list(DOMAIN[:size]),
                nearby_gap_scaled=gap_interval(candidates[DOMAIN[:size]]),
                loser_upper_squared_scaled_8S=max(losers, default=None),
                winner_lower_squared_scaled_8S=threshold)


def report():
    return dict(scale=S, rows=[optimize(i) for i in (1,2,3,4)])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    action = p.add_mutually_exclusive_group()
    action.add_argument("--write", action="store_true")
    action.add_argument("--verify", action="store_true")
    opt = p.parse_args()
    data = report()
    if opt.write:
        TARGET.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    if opt.verify and json.loads(TARGET.read_text(encoding="utf-8")) != data:
        raise ArithmeticError("Stored certificate differs")
    print("Count  Example optimum     Best minimum gap     First odd lines")
    for r in data["rows"]:
        print(f'{r["count"]:5}  {str(r["lines"]):19} {r["best_gap_scaled"][0]/S:.12f}'
              f'       {r["nearby_gap_scaled"][0]/S:.12f}')

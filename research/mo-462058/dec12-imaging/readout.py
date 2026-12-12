"""Exact corner-return histogram and error margin for two hypothetical binary images.

Coordinates index a nonnegative square lattice. All listed pixels are marked.
Every unlisted pixel is zero. A closed walk counts each visit including both
endpoints. No medical, physical transport or random noise model is assumed.
"""
from collections import Counter, defaultdict
from math import comb
import argparse
import json


def histogram(image, half):
    """Multiset of readings after 2*half steps. Join independent half paths at the midpoint."""
    if half < 0:
        raise ValueError("Half-length must be nonnegative")
    fronts = {(0, 0): Counter({0: 1})}
    for _ in range(half):
        following = defaultdict(Counter)
        for (x, y), counts in fronts.items():
            bit = int((x, y) in image)
            for a, b in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                if a >= 0 and b >= 0:
                    for value, n in counts.items():
                        following[a, b][value+bit] += n
        fronts = following
    result = Counter()
    for point, counts in fronts.items():
        bit = int(point in image)
        for x, p in counts.items():
            for y, q in counts.items():
                result[x+y+bit] += p*q
    return result


def split(x, n):
    part = Counter()
    for key, amount in sorted(x.items()):
        if n <= 0:
            break
        part[key] = min(amount, n)
        n -= part[key]
    assert n == 0
    return part


def analyze(a, b, half, errors):
    A, B = histogram(a, half), histogram(b, half)
    if errors < 0:
        raise ValueError("The error budget cannot be negative")
    assert A.total() == B.total()
    distance = (A-B).total()
    result = dict(length=2*half, walks=A.total(), first=dict(sorted(A.items())),
                  second=dict(sorted(B.items())), distance=distance,
                  max_safe_errors=(distance-1)//2 if distance else None,
                  distinguishable=2*errors < distance)
    if not result["distinguishable"]:
        # Construct an observation compatible with both images, as in Readout.lean.
        overlap = (A & B) + split(A-B, distance//2) + split(B-A, distance-distance//2)
        assert overlap.total() == A.total()
        assert (A-overlap).total() <= errors and (B-overlap).total() <= errors
        result["ambiguous_observation"] = dict(sorted(overlap.items()))
    return result


def example(r):
    if r < 3:
        raise ValueError("The sharp example requires radius at least three")
    d = (r-1)//2
    return {(r, 0), (r-d, d)}, {(r, 0), (d, r-d)}, r+d


def parse_image(text):
    points = json.loads(text)
    if not isinstance(points, list) or not all(
        isinstance(p, list) and len(p) == 2 and all(type(x) is int and x >= 0 for x in p)
        for p in points
    ):
        raise ValueError("Supply a JSON list of nonnegative integer coordinate pairs")
    return set(map(tuple, points))


def check():
    # A second implementation directly propagates walks, without joining half paths.
    def direct(image, n):
        states = Counter({(0, 0, int((0, 0) in image)): 1})
        for step in range(2*n):
            nxt = Counter()
            for (x, y, value), cnt in states.items():
                for a, b in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                    if a >= 0 and b >= 0 and a+b <= 2*n-step-1:
                        nxt[a,b,value+int((a,b) in image)] += cnt
            states = nxt
        return Counter({k: c for (_, _, k), c in states.items()})

    for image in (set(), {(0,0)}, {(0,0), (2,0), (0,1), (1,1)}):
        for n in range(9):
            assert histogram(image,n) == direct(image,n)
    for r in range(3,16):
        a, b, n = example(r)
        for j in range(n):
            assert histogram(a,j) == histogram(b,j)
        d = (r-1)//2
        margin = 4*comb(2*d,d)*comb(r,d)
        assert analyze(a,b,n,margin//2-1)["distinguishable"]
        assert not analyze(a,b,n,margin//2)["distinguishable"]
        assert histogram(a,n) == direct(a,n) and histogram(b,n) == direct(b,n)
    print("Direct propagation, sharp lengths and both sides of the error threshold passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=int, default=7)
    parser.add_argument("--first", type=parse_image, help='e.g. "[[7,0],[4,3]]"')
    parser.add_argument("--second", type=parse_image, help='e.g. "[[7,0],[3,4]]"')
    parser.add_argument("--length", type=int, help="Even return length")
    parser.add_argument("--errors", type=int, default=0)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if args.first is None and args.second is None:
        if not 3 <= args.radius <= 50:
            parser.error("Choose radius 3 to 50 for the worked example")
        first, second, n = example(args.radius)
    elif args.first is None or args.second is None or args.length is None:
        parser.error("Supply both custom images and an even length")
    else:
        first, second = args.first, args.second
    if args.length is not None:
        if args.length % 2 or not 0 <= args.length <= 150:
            parser.error("Choose an even length between 0 and 150")
        n = args.length // 2
    if args.errors < 0:
        parser.error("Supply a nonnegative number of changed readings")
    print(json.dumps(dict(image_a=sorted(first), image_b=sorted(second),
                          error_budget=args.errors, **analyze(first,second,n,args.errors)), indent=2))


if __name__ == "__main__":
    main()

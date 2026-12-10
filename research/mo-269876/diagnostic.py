"""Conditional Markov diagnostic for a time-ordered sequence of signal states.

Example: python diagnostic.py --states 0,2,0,5,2,5,0 --draws 999
The score is fixed before observing the sequence. A higher value means a
previous reading better predicts the next one at the same current state.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, prod
from random import Random


def determinant(a):
    """Fraction-free Bareiss elimination with row interchanges."""
    a = [row.copy() for row in a]
    sign, prev, n = 1, 1, len(a)
    if not n:
        return 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[k][k] * a[i][j] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[-1][-1]


def number_of_trails(counts, start, end):
    """Distinct state strings with prescribed start, end, and directed edge counts."""
    counts = {k:v for k,v in counts.items() if v}
    if not counts:
        return int(start == end)
    vertices = sorted({start,end}|{v for pair in counts for v in pair})
    out = {v:0 for v in vertices}
    inc = out.copy()
    for (u,v),m in counts.items():
        out[u] += m
        inc[v] += m
    if any(out[v]-inc[v] != int(v==start)-int(v==end) for v in vertices):
        return 0
    others = [v for v in vertices if v != end]
    if any(out[v] == 0 for v in others):
        return 0
    minor = [[(out[i] if i==j else 0)-counts.get((i,j),0) for j in others] for i in others]
    trees = determinant(minor)
    num = trees*factorial(out[end])*prod(factorial(out[v]-1) for v in others)
    den = prod(factorial(m) for m in counts.values())
    q,r = divmod(num,den)
    assert r == 0
    return q


def conditional_draw(counts,start,end,rng):
    counts = counts.copy()
    current = start
    path = [start]
    for _ in range(sum(counts.values())):
        options = []
        for (i,j),v in counts.items():
            if i == current and v:
                counts[i,j] -= 1
                ways = number_of_trails(counts,j,end)
                counts[i,j] += 1
                if ways:
                    options.append((j,ways))
        idx = rng.randrange(sum(w for _,w in options))
        for j,w in options:
            if idx < w:
                counts[current,j] -= 1
                path.append(j)
                current = j
                break
            idx -= w
    assert current == end
    return path


def predictability(path):
    """Correct guesses by the best empirical two-reading lookup table."""
    triples = list(zip(path,path[1:],path[2:]))
    if len(path) >= 3 and path[-1] == path[0]:
        triples.append((path[-2],path[0],path[1]))
    cells = defaultdict(Counter)
    for a,b,c in triples:
        cells[a,b][c] += 1
    return sum(max(row.values()) for row in cells.values())


def example():
    leaves = list(range(1,16))*2
    trace = [0]
    for j in leaves:
        trace.extend([j,0])
    counts = Counter(zip(trace,trace[1:]))
    total = number_of_trails(counts,0,0)
    assert total == factorial(30)//2**15
    # Cyclic perfect prediction requires a single 15-cycle in leaf order.
    assert predictability(trace)==len(trace)-1
    p = Fraction(factorial(15), total)
    assert p < Fraction(1,10**15)
    assert Counter(trace[:-1]) == Counter(trace[1:])
    print(f"61 synthetic readings, 16 states; identical origin and arrival histograms.")
    print(f"Exact conditional upper tail = {p} ({float(p):.5g}).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--states",help="comma-separated state labels, in observation order")
    parser.add_argument("--draws",type=int,default=999)
    parser.add_argument("--seed",type=int,help="optional seed for a reproducible reference simulation")
    args = parser.parse_args()
    if args.states is None:
        example()
    else:
        path = [int(i) for i in args.states.split(",")]
        if len(path)<3 or args.draws<1:
            parser.error("Supply at least three readings and one or more reference draws.")
        counts = Counter(zip(path,path[1:]))
        statistic = predictability(path)
        size = number_of_trails(counts,path[0],path[-1])
        rng = Random(args.seed)
        above = sum(predictability(conditional_draw(counts,path[0],path[-1],rng)) >= statistic
                    for _ in range(args.draws))
        print(f"Conditional reference set contains {size} compatible traces.")
        print(f"Monte Carlo rank p-value with ties counted conservatively: "
              f"{Fraction(1+above,1+args.draws)} ({args.draws} reference draws).")

"""Exact all-site availability and single-link upgrade values in a fixed Petersen layout."""
import argparse
import json
from fractions import Fraction
from functools import cache

from planner import EDGES


@cache
def kernel_connected(broken):
    neighbors = [[] for _ in range(10)]
    for i, (u, v) in enumerate(EDGES):
        if not (broken >> i) & 1:
            neighbors[u].append(v)
            neighbors[v].append(u)
    stack = [0]
    seen = {0}
    while stack:
        for v in neighbors[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == 10


def combine(first, second):
    """Unnormalized weights for zero and one failures among two disjoint groups."""
    a, b = first
    c, d = second
    return a * c, a * d + b * c


def evaluate(corridors):
    """Return availability and ordered per-link Birnbaum importances as Fractions.

    Supply one ordered iterable of independent survival probabilities per corridor
    in planner.EDGES order. An empty corridor identifies its endpoints.
    """
    corridors = [list(map(Fraction, row)) for row in corridors]
    if len(corridors) != len(EDGES):
        raise ValueError("Supply exactly fifteen corridor lists in planner.EDGES order.")
    prefix = []
    states = []
    weights = []
    denominator = 1
    for row in corridors:
        head = [(1, 0)]
        terms = []
        for p in row:
            if not 0 <= p <= 1:
                raise ValueError("Each link survival probability must lie in [0, 1].")
            pair = (p.numerator, p.denominator - p.numerator)
            terms.append(pair)
            head.append(combine(head[-1], pair))
            denominator *= p.denominator
        states.append(head[-1])
        prefix.append(head)
        weights.append(terms)

    # Build from the leaves. Node j fixes the first i broken/intact flags.
    levels = [None] * (len(EDGES) + 1)
    levels[-1] = [int(kernel_connected(j)) for j in range(1 << len(EDGES))]
    for i in reversed(range(len(EDGES))):
        intact, single = states[i]
        following = levels[i + 1]
        levels[i] = [intact * following[j] + single * following[j + (1 << i)]
                     for j in range(1 << i)]
    availability = Fraction(levels[0][0], denominator)

    # Outer weights contain only the first i corridors, inner weights only those after i.
    outer = [1]
    importance = []
    for i, (intact, single) in enumerate(states):
        following = levels[i + 1]
        coeff_intact = sum(w * following[j] for j, w in enumerate(outer))
        coeff_single = sum(w * following[j + (1 << i)] for j, w in enumerate(outer))
        outer = [w * intact for w in outer] + [w * single for w in outer]
        row_values = []
        tail = (1, 0)
        for k in reversed(range(len(corridors[i]))):
            no_other, one_other = combine(prefix[i][k], tail)
            up = coeff_intact * no_other + coeff_single * one_other
            down = coeff_single * no_other
            row_values.append(Fraction(up - down, denominator // corridors[i][k].denominator))
            tail = combine(weights[i][k], tail)
        importance.append(row_values[::-1])
    return availability, importance


def single_replacement_ratings(corridors, target):
    """Return required survival per position, or None if one replacement cannot meet target."""
    target = Fraction(target)
    if not 0 <= target <= 1:
        raise ValueError("The all-site target must lie in [0,1].")
    corridors = [list(map(Fraction,row)) for row in corridors]
    value, sensitivity = evaluate(corridors)
    gain = max(Fraction(0),target-value)
    ratings = []
    for row, efforts in zip(corridors,sensitivity):
        required = []
        for p,eff in zip(row,efforts):
            if gain == 0:
                required.append(p)
            elif eff * (1-p) < gain:
                required.append(None)
            else:
                required.append(p + gain/eff)
        ratings.append(required)
    return ratings


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", help="JSON array of fifteen link-probability arrays")
    parser.add_argument("--target",type=Fraction,
                        help="Print the minimum replacement rating per link to meet this all-site target")
    args = parser.parse_args()
    with open(args.file, encoding="utf-8") as source:
        rows = json.load(source, parse_float=Fraction)
    availability, values = evaluate(rows)
    print(f"All sites connected: {availability} ({float(availability):.8%})")
    for ends, row in zip(EDGES, values):
        if row:
            print(f"{ends}: " + ", ".join(str(p) for p in row))
    if args.target is not None:
        print("Required replacement survival at each position (unattainable means even a perfect part falls short):")
        for ends,row in zip(EDGES,single_replacement_ratings(rows,args.target)):
            if row:
                print(f"{ends}: " + ", ".join("unattainable" if r is None else str(r) for r in row))

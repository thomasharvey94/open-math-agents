"""Enumerate every flat sign mask of an order-36 real Hadamard transform."""
from collections import Counter, defaultdict
from itertools import combinations
import argparse
import json


def latin_hadamard(square):
    """The symmetric Latin-square graph construction on the 36 cells."""
    if len(square) != 6 or any(set(line) != set(range(6))
                              for line in [*square, *zip(*square)]):
        raise ValueError("expected a Latin square of order six")
    cells = [(r, c, square[r][c]) for r in range(6) for c in range(6)]
    return [[-1 if u != v and any(a == b for a, b in zip(u, v)) else 1
             for v in cells] for u in cells]


def negative_mask(entries):
    return sum(1 << i for i, value in enumerate(entries) if value == -1)


def verify_hadamard(matrix):
    if len(matrix) != 36 or any(len(row) != 36 or not set(row) <= {-1, 1}
                                for row in matrix):
        raise ValueError("expected 36 rows and columns of signs")
    rows = [negative_mask(row) for row in matrix]
    if any((a ^ b).bit_count() != 18 for a, b in combinations(rows, 2)):
        raise ValueError("rows must be orthogonal")
    return rows


def half_syndromes(columns):
    """The ternary sum of selected columns, using bit planes for 1 and -1."""
    low = (1 << 36) - 1
    states = [(0, 0)]
    for minus in columns:
        plus = low ^ minus
        old = states
        states = old + [(((low ^ (p | m)) & plus) | (m & minus),
                         (p & plus) | ((low ^ (p | m)) & minus)) for p, m in old]
    return states


def flat_masks(matrix):
    """Yield input and output negative-position masks, one per antipodal pair.

    A positive first *normalized* input coordinate selects the representative.
    Output signs are in original row coordinates.
    """
    rows = verify_hadamard(matrix)
    normalization = rows[0]
    normalized_rows = [row ^ normalization for row in rows]
    columns = [sum(((row >> j) & 1) << i for i, row in enumerate(normalized_rows))
               for j in range(36)]
    table = defaultdict(list)
    # Position 0 is fixed positive. Split the other 35 columns into 17 and 18.
    for bits, (positive, negative) in enumerate(half_syndromes(columns[1:18])):
        table[positive, negative, bits.bit_count() % 2].append(bits << 1)
    for bits, (positive, negative) in enumerate(half_syndromes(columns[18:])):
        needed = (negative, positive, 1 - bits.bit_count() % 2)
        for first in table.get(needed, ()):
            mask = normalization ^ first ^ (bits << 18)
            dots = [36 - 2 * (row ^ mask).bit_count() for row in rows]
            if any(abs(d) != 6 for d in dots):
                raise AssertionError("modular filter disagrees with direct transform")
            yield mask, negative_mask([-1 if d < 0 else 1 for d in dots])


def summary(matrix):
    weights = Counter()
    eigen = Counter()
    all_bits = (1 << 36) - 1
    for x, y in flat_masks(matrix):
        weights.update((x.bit_count(), 36 - x.bit_count()))
        if x == y:
            eigen["positive"] += 2
        if x ^ y == all_bits:
            eigen["negative"] += 2
    return {"signed_flat_inputs": sum(weights.values()),
            "positive_eigenvectors": eigen["positive"],
            "negative_eigenvectors": eigen["negative"],
            "input_weight_counts": dict(sorted(weights.items()))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--square", help="JSON file with six rows of symbols 0 through 5")
    args = parser.parse_args()
    if args.square:
        with open(args.square, encoding="utf-8") as source:
            square = json.load(source)
    else:
        square = [[(r + c) % 6 for c in range(6)] for r in range(6)]
    print(json.dumps(summary(latin_hadamard(square)), indent=2))

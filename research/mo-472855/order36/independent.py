"""Independent mod-3 elimination and binary free-coordinate enumeration."""
import numpy as np
from compare import representatives
from census import flat_masks, latin_hadamard


def reduced_rows(matrix):
    # Normalize the columns so the first row is positive.
    rows = [[(a * b) % 3 for a, b in zip(row, matrix[0])] for row in matrix]
    pivots = []
    for j in range(len(rows[0])):
        rank = len(pivots)
        choice = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if choice is None:
            continue
        rows[choice], rows[rank] = rows[rank], rows[choice]
        scale = rows[rank][j]
        rows[rank] = [(scale * a) % 3 for a in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[j]:
                rows[i] = [(a - row[j] * b) % 3 for a, b in zip(row, rows[rank])]
        pivots.append(j)
    return pivots, rows[:len(pivots)]


def subset_tables(indices, equations):
    sums = np.zeros((1, len(equations)), dtype=np.uint8)
    masks = np.zeros(1, dtype=np.uint64)
    for j in indices:
        column = np.array([e[j] for e in equations], dtype=np.uint8)
        sums = np.concatenate((sums, sums + column))
        masks = np.concatenate((masks, masks | np.uint64(1 << j)))
    return sums, masks


def independent_masks(matrix):
    pivots, equations = reduced_rows(matrix)
    free = [i for i in range(36) if i not in pivots]
    lower, lower_masks = subset_tables(free[:12], equations)
    upper, upper_masks = subset_tables(free[12:], equations)
    normalizer = sum(1 << i for i in range(36) if matrix[0][i] == -1)
    pivot_bits = np.array([1 << i for i in pivots], dtype=np.uint64)
    for addition, high_mask in zip(upper, upper_masks):
        residues = (lower + addition) % 3
        # Each pivot is minus its residue; residue 1 gives forbidden pivot 2.
        valid = ~(residues == 1).any(axis=1)
        pivot_masks = (residues[valid] == 2).astype(np.uint64) @ pivot_bits
        for mask in (high_mask | lower_masks[valid] | pivot_masks).tolist():
            if mask & 1 == 0 and mask.bit_count() % 2 == 1:
                yield mask ^ normalizer


if __name__ == "__main__":
    for index, square in representatives():
        matrix = latin_hadamard(square)
        actual = set(independent_masks(matrix))
        expected = {mask for mask, _ in flat_masks(matrix)}
        if actual != expected:
            raise AssertionError((index, len(actual - expected), len(expected - actual)))
        print(f"Class {index}: both algorithms recover the same {len(actual)} pairs", flush=True)

"""Small exact reference implementation for MathOverflow 342016.

The caller supplies a proven rational upper bound and a prime modulus. A
successful projected test certifies equality. False indicates an inconclusive
projection. All arithmetic in the black-box calculation is performed modulo p.
"""

from random import Random


def complexity(moments, p):
    """Berlekamp–Massey linear complexity over the prime field."""
    connection = [1]
    backup = [1]
    length = 0
    shift = 1
    previous = 1
    for t, value in enumerate(moments):
        discrepancy = (value + sum(connection[i] * moments[t - i]
                                   for i in range(1, length + 1))) % p
        if discrepancy == 0:
            shift += 1
            continue
        saved = connection[:]
        factor = discrepancy * pow(previous, -1, p) % p
        new_size = shift + len(backup)
        connection.extend([0] * (new_size - len(connection)))
        for i, coefficient in enumerate(backup):
            connection[i + shift] = (connection[i + shift] - factor * coefficient) % p
        if 2 * length <= t:
            length = t + 1 - length
            backup, previous, shift = saved, discrepancy, 1
        else:
            shift += 1
    return length


def test_rank(rows, width, rank_bound, p, seed):
    """Rows are lists of (column index, integer coefficient), indexed from 0."""
    n = len(rows)
    if not 0 <= rank_bound <= min(n, width):
        raise ValueError("the upper bound must be within the matrix dimensions")
    k = n - rank_bound
    rng = Random(seed)
    weights = [rng.randrange(1, p) for _ in range(width)]
    added_rows = [[rng.randrange(p) for _ in range(k)] for _ in range(n)]
    scales = [rng.randrange(1, p) for _ in range(n)]
    left = [rng.randrange(p) for _ in range(n)]
    state = [rng.randrange(p) for _ in range(n)]

    def apply(x):
        at_x = [0] * width
        ut_x = [0] * k
        for row, value, added in zip(rows, x, added_rows):
            for j, entry in row:
                at_x[j] += entry * value
            for j, entry in enumerate(added):
                ut_x[j] += entry * value
        weighted = [w * a % p for w, a in zip(weights, at_x)]
        ut_x = [a % p for a in ut_x]
        result = []
        for row, added, scale in zip(rows, added_rows, scales):
            original = sum(entry * weighted[j] for j, entry in row)
            completion = sum(a * b for a, b in zip(added, ut_x))
            result.append(scale * (original + completion) % p)
        return result

    moments = []
    for _ in range(2 * n):
        state = apply(state)
        moments.append(sum(a * b for a, b in zip(left, state)) % p)
    return complexity(moments, p) == n


def rank_mod(rows, width, p):
    """Exact elimination baseline for checking the small examples."""
    dense = [[0] * width for _ in rows]
    for i, row in enumerate(rows):
        for j, value in row:
            dense[i][j] = (dense[i][j] + value) % p
    rank = 0
    for j in range(width):
        pivot = next((i for i in range(rank, len(dense)) if dense[i][j]), None)
        if pivot is None:
            continue
        dense[rank], dense[pivot] = dense[pivot], dense[rank]
        inverse = pow(dense[rank][j], -1, p)
        for i in range(rank + 1, len(dense)):
            coefficient = dense[i][j] * inverse % p
            dense[i] = [(v - coefficient * w) % p for v, w in zip(dense[i], dense[rank])]
        rank += 1
    return rank


def demonstrate():
    p = 101
    rows = [[(0, 1), (5, 2)], [(2, 1), (6, 3)], [(1, 2), (3, 1)],
            [(4, 1)], [(0, 3), (2, -1), (5, 6), (6, -3)]]
    assert rank_mod(rows, 8, p) == 4
    passes = sum(test_rank(rows, 8, 4, p, seed) for seed in range(100))
    false_passes = sum(test_rank(rows, 8, 5, p, seed) for seed in range(100))
    assert passes > 0 and false_passes == 0
    print(f"5 by 8 example, exact rank 4: {passes}/100 certified with upper bound 4.")
    print(f"Same matrix, upper bound 5: {false_passes}/100 certified.")

    rng = Random(9206)
    checked = 0
    for n in range(1, 8):
        for m in range(1, 10):
            for _ in range(10):
                a = [[(j, rng.randrange(-4, 5)) for j in range(m) if rng.random() < 0.25]
                     for _ in range(n)]
                rank = rank_mod(a, m, p)
                for target in range(rank, min(n, m) + 1):
                    if test_rank(a, m, target, p, rng.randrange(2**32)):
                        assert target == rank
                    checked += 1
    print(f"Cross-checked {checked} finite-field probes against exact Gaussian elimination.")


if __name__ == "__main__":
    demonstrate()

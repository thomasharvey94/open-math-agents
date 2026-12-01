"""Check the window automaton against exact matrix nullities for small sizes."""
from fractions import Fraction
from itertools import product
from math import comb

SIGNS = (-1, 1)


def window(a, b, c):
    return (a + b, -b, -b, b + c)


def decode(block):
    p, q, r, s = block
    if r != q:
        return None
    a, b, c = p + q, -q, s + q
    if all(t in SIGNS for t in (a, b, c)):
        return (a, b, c)
    return None


def accept(blocks):
    tail = None
    for block in blocks:
        triple = decode(block)
        if triple is None or (tail is not None and triple[:2] != tail):
            return False
        tail = triple[1:]
    return tail is not None


def matrix(word):
    n = len(word) - 1
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = word[i] + word[i + 1]
    for i in range(n - 1):
        m[i][i + 1] = m[i + 1][i] = -word[i + 1]
    return m


def windows(m):
    return [(m[i][i], m[i][i+1], m[i+1][i], m[i+1][i+1])
            for i in range(len(m) - 1)]


def nullity(m):
    rows = [list(map(Fraction, row)) for row in m]
    n = len(rows)
    rank = 0
    for j in range(n):
        pivot = next((i for i in range(rank, n) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, n):
            if rows[i][j]:
                scale = rows[i][j] / rows[rank][j]
                rows[i] = [u - scale*v for u, v in zip(rows[i], rows[rank])]
        rank += 1
    return n - rank


if __name__ == "__main__":
    alphabet = {window(*abc) for abc in product(SIGNS, repeat=3)}
    assert len(alphabet) == 8
    for length in range(1, 5):
        words = {tuple(window(*w[i:i+3]) for i in range(length))
                 for w in product(SIGNS, repeat=length+2)}
        assert words == {bs for bs in product(alphabet, repeat=length) if accept(bs)}
    for m in range(3, 12):
        total = 0
        for word in product(SIGNS, repeat=m):
            mat = matrix(word)
            assert accept(windows(mat))
            d = nullity(mat)
            assert d == int(sum(word) == 0)
            total += d
        assert total == (comb(m, m//2) if m % 2 == 0 else 0)
        print(f"{m-1} rows: total nullity {total} over {2**m} matrices")


"""Compare Cline deletion to independently computed exact Moore–Penrose inverses."""
from itertools import product

from sympy import I, Matrix, simplify, zeros


def drop(a, inverse, i):
    col = a[:, i]
    row = inverse[i, :]
    b = a.copy()
    b.col_del(i)
    g = inverse.copy()
    g.row_del(i)
    pivot = simplify(1 - (row * col)[0])
    if pivot:
        z = g + (g * col) * row / pivot
    else:
        d = row.H
        h = simplify((row * d)[0])
        assert h.is_positive
        z = g - (g * d) * row / h
    z = z.applyfunc(simplify)
    assert bool(pivot) == (a.rank() == b.rank())
    assert z == b.pinv().applyfunc(simplify)
    return b, z


cases = [Matrix(2, 3, values) for values in product((0, 1), repeat=6)]
cases += [Matrix([[1, I, 0], [I, -1, 0]]), Matrix([[1, 2, I], [I, -1, 2-I]]),
          Matrix([[1], [I], [2]]), zeros(0, 2)]
checks = 0
for a in cases:
    x = a.pinv().applyfunc(simplify)
    for i in range(a.cols):
        b, y = drop(a, x, i)
        checks += 1
        for j in range(b.cols):
            drop(b, y, j)
            checks += 1
print(f"{checks} exact real and complex checks, including dependent and independent deletions.")

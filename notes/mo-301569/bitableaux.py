"""Colored Robinson--Schensted with an explicit inverse for signed permutations."""
from bisect import bisect_left, bisect_right
from itertools import permutations, product
from math import factorial


def insert(tableau, value):
    """Insert by row bumping and return the row where the new box appeared."""
    for row_index, row in enumerate(tableau):
        index = bisect_right(row, value)
        if index == len(row):
            row.append(value)
            return row_index
        row[index], value = value, row[index]
    tableau.append([value])
    return len(tableau) - 1


def reverse_insert(tableau, row_index):
    value = tableau[row_index].pop()
    if not tableau[row_index]:
        tableau.pop(row_index)
    for upper in reversed(tableau[:row_index]):
        index = bisect_left(upper, value) - 1
        assert index >= 0
        upper[index], value = value, upper[index]
    return value


def encode(word):
    inserts, records = [[], []], [[], []]
    for position, signed in enumerate(word, start=1):
        component = int(signed < 0)
        row = insert(inserts[component], abs(signed))
        if row == len(records[component]):
            records[component].append([])
        records[component][row].append(position)
    freeze = lambda pair: tuple(tuple(tuple(row) for row in part) for part in pair)
    return freeze(inserts), freeze(records)


def decode(data):
    inserts, records = ([[list(row) for row in tab] for tab in pair] for pair in data)
    n = sum(len(row) for tab in records for row in tab)
    word = [0] * n
    for position in range(n, 0, -1):
        component, row = next((c, i) for c, tab in enumerate(records)
                              for i, r in enumerate(tab) if r[-1] == position)
        records[component][row].pop()
        if not records[component][row]:
            records[component].pop(row)
        value = reverse_insert(inserts[component], row)
        word[position - 1] = -value if component else value
    return tuple(word)


def valid(tab):
    return (all(a < b for row in tab for a, b in zip(row, row[1:]))
            and all(len(a) >= len(b) and all(x < y for x, y in zip(a, b))
                    for a, b in zip(tab, tab[1:])))


if __name__ == "__main__":
    for n in range(7):
        count = 0
        for perm in permutations(range(1, n+1)):
            for signs in product((1, -1), repeat=n):
                if sum(s < 0 for s in signs) % 2:
                    continue
                word = tuple(a * s for a, s in zip(perm, signs))
                encoded = encode(word)
                ps, qs = encoded
                assert decode(encoded) == word
                assert all(valid(tab) for pair in encoded for tab in pair)
                assert all(tuple(map(len, p)) == tuple(map(len, q)) for p, q in zip(ps, qs))
                assert sum(map(len, ps[1])) == sum(s < 0 for s in signs)
                count += 1
        assert count == (1 if n == 0 else factorial(n) * 2 ** (n-1))
        print(n, count)
    print("Worked example:", encode((-4, 3, -1, 5, 2)))


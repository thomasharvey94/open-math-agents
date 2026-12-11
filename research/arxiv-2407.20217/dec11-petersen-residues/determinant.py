"""Verify the six-row determinant representation coefficient by coefficient."""
from itertools import combinations
from radial import EDGES, connected


def cycle_matrix():
    tree = [[] for _ in range(10)]
    rows = []
    for index, (start, end) in enumerate(EDGES):
        parent = {end: None}
        stack = [end]
        while stack:
            u = stack.pop()
            for v, edge, sign in tree[u]:
                if v not in parent:
                    parent[v] = (u, edge, sign)
                    stack.append(v)
        if start not in parent:
            tree[start].append((end, index, 1))
            tree[end].append((start, index, -1))
            continue
        row = [0]*15
        row[index] = 1
        u = start
        while u != end:
            u, edge, sign = parent[u]
            row[edge] = sign
        rows.append(row)
    assert len(rows) == 6
    return rows


def det(matrix):
    a = [r[:] for r in matrix]
    previous = sign = 1
    for i in range(len(a)-1):
        j = next((j for j in range(i,len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            sign = -sign
            a[i],a[j] = a[j],a[i]
        for j in range(i+1,len(a)):
            for l in range(i+1,len(a)):
                numerator = a[i][i]*a[j][l]-a[j][i]*a[i][l]
                assert numerator % previous == 0
                a[j][l] = numerator//previous
        previous = a[i][i]
    return sign*a[-1][-1]


if __name__ == '__main__':
    b = cycle_matrix()
    count = total = 0
    for subset in combinations(range(15),6):
        mask = sum(1<<i for i in subset)
        coefficient = det([[row[i] for i in subset] for row in b])**2
        assert coefficient == int(connected(mask))
        count += 1
        total += coefficient
    assert (count,total) == (5005,2000)
    print('All 5005 sixth-order coefficients match squared minors, 2000 nonzero.')

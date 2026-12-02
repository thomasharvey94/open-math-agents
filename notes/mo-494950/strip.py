"""Integer certificates for congruent-sheet cube wrapping (standard Python only)."""
import argparse
import itertools
from collections import defaultdict, deque
from dataclasses import dataclass


def edge(p, q):
    return tuple(sorted((p, q)))


def square(axis, side, i, j):
    def vertex(x, y):
        point = [i + x, j + y]
        point.insert(axis, side)
        return tuple(point)
    return tuple(vertex(x, y) for x, y in ((0, 0), (1, 0), (1, 1), (0, 1)))


def edges(cell):
    return [edge(cell[i - 1], cell[i]) for i in range(4)]


def d2(p, q):
    return sum((x - y) ** 2 for x, y in zip(p, q))


# Vertices in each source tile are bottom left, bottom right, top right, top left.
SOURCE = ((0, 0), (1, 0), (1, 1), (0, 1))
SPLITS = (((0, 1, 2), (0, 2, 3)), ((0, 1, 3), (1, 2, 3)))


def rigid(images, split):
    return all(d2(SOURCE[i], SOURCE[j]) == d2(images[i], images[j])
               for tri in SPLITS[split] for i, j in itertools.combinations(tri, 2))


@dataclass(frozen=True)
class Tile:
    cell: tuple
    images: tuple
    split: int


def construct(m):
    if m < 1:
        raise ValueError("the mesh size must be positive")
    cells = [square(a, b, i, j) for a in range(3) for b in (0, m)
             for i in range(m) for j in range(m)]
    incident = defaultdict(list)
    for cell in cells:
        for seam in edges(cell):
            incident[seam].append(cell)
    tape = []
    current = None

    def cross(cell, target):
        nonlocal current
        low, high = current
        for r0, r1 in (target, target[::-1]):
            images = (low, r0, r1, high)
            for split in (0, 1):
                if rigid(images, split):
                    tape.append(Tile(cell, images, split))
                    current = (r0, r1)
                    return
        raise AssertionError("incompatible edge images")

    def bridge(target):
        origin = edge(*current)
        if origin == target:
            return
        queue = deque([origin])
        previous = {origin: None}
        while target not in previous:
            seam = queue.popleft()
            for cell in incident[seam]:
                for other in edges(cell):
                    if other not in previous:
                        previous[other] = seam, cell
                        queue.append(other)
        chain = []
        seam = target
        while seam != origin:
            parent, cell = previous[seam]
            chain.append((cell, seam))
            seam = parent
        for cell, seam in reversed(chain):
            cross(cell, seam)

    # Consecutive faces share an edge, including the passage from z=0 to x=m.
    for axis, side in ((0, 0), (1, 0), (2, 0), (0, m), (1, m), (2, m)):
        for j in range(m):
            for pos in range(m):
                i = m - 1 - pos if j % 2 else pos
                cell = square(axis, side, i, j)
                left, _, right, _ = edges(cell)
                start, finish = (right, left) if j % 2 else (left, right)
                if current is None:
                    current = start
                bridge(start)
                cross(cell, finish)
    return tape


def verify(m, tape):
    required = {square(a, b, i, j) for a in range(3) for b in (0, m)
                for i in range(m) for j in range(m)}
    covered = set()
    last = None
    for tile in tape:
        v = tile.images
        assert tile.cell in required and set(v) <= set(tile.cell)
        assert rigid(v, tile.split)
        assert last is None or last == (v[0], v[3])
        last = (v[1], v[2])
        if len(set(v)) == 4:
            covered.add(tile.cell)
    assert covered == required
    assert len(tape) <= 6 * m * m + 32 * m
    return len(tape)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mesh", type=int, nargs="+")
    args = parser.parse_args()
    for m in args.mesh:
        ntiles = verify(m, construct(m))
        print(f"mesh {m}: {ntiles} tiles, unit-cube area {ntiles}/{m*m}")


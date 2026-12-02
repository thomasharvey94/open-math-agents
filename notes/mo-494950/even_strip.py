"""Direct even-mesh cube wrapping. Run beside strip.py, without third-party packages."""
import argparse
from strip import Tile, edge, rigid, square, verify

# Fixed coordinate, starting corner, row-advance axis. The other tangent axis
# is the direction traversed by each long row. Coordinates are x, y, z.
ROUTE = (
    (0, (0, 0, 0), 1),
    (2, (0, 1, 0), 0),
    (1, (1, 1, 0), 2),
    (0, (1, 1, 1), 1),
    (2, (1, 0, 1), 0),
    (1, (0, 0, 1), 0),
)


def wrapping(m):
    if m < 2 or m % 2:
        raise ValueError("the mesh must be even and at least 2")
    current = None
    last_cell = None

    def step(cell, target):
        for b, c in (target, target[::-1]):
            images = (current[0], b, c, current[1])
            for split in (0, 1):
                if rigid(images, split):
                    return Tile(cell, images, split), (b, c)
        raise AssertionError("incompatible seam")

    for normal, corner, advance in ROUTE:
        travel = 3 - normal - advance

        def point(u, v):
            p = [0, 0, 0]
            p[normal] = m * corner[normal]
            p[advance] = m - v if corner[advance] else v
            p[travel] = m - u if corner[travel] else u
            return tuple(p)

        for row in range(m):
            for col in range(m):
                start = m - col if row % 2 else col
                finish = start + (-1 if row % 2 else 1)
                source = edge(point(start, row), point(start, row + 1))
                target = edge(point(finish, row), point(finish, row + 1))
                lo = tuple(min(a, b) for a, b in zip(point(start,row), point(finish,row+1)))
                i, j = (lo[a] for a in range(3) if a != normal)
                cell = square(normal, lo[normal], i, j)
                if current is None:
                    current = source
                elif col == 0 and row > 0:
                    # The last and next row share this edge, perpendicular to both rims.
                    middle = edge(point(start, row), point(finish, row))
                    tile, current = step(last_cell, middle)
                    yield tile
                    tile, current = step(cell, source)
                    yield tile
                elif col == 0 and edge(*current) != source:
                    # At a face change both seams are edges of the first corner cell.
                    tile, current = step(cell, source)
                    yield tile
                tile, current = step(cell, target)
                yield tile
                last_cell = cell


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mesh", type=int, nargs="+")
    for m in parser.parse_args().mesh:
        tape = list(wrapping(m))
        count = verify(m, tape)
        assert count == 6 * m * m + 12 * (m - 1) + 4
        print(f"mesh {m}: {count} tiles, exact scaled area {count}/{m*m}")


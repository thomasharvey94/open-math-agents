"""Read the integer vertices emitted by even_strip and check oriented affine tile placements."""
import argparse
from dataclasses import dataclass
from itertools import product

from even_strip import wrapping
from strip import square


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


@dataclass(frozen=True)
class Placement:
    kind: str
    origin: tuple
    across: tuple
    up: tuple

    def point(self, s, t):
        return tuple(o + s * a + t * b for o, a, b in zip(self.origin, self.across, self.up))

    def edge(self, side):
        if side == "in":
            return self.point(0, 0), self.point(0, 1)
        if self.kind == "opposite":
            return self.point(1, 0), self.point(1, 1)
        if self.kind == "atTop":
            return self.point(0, 1), self.point(1, 1)
        return self.point(1, 0), self.point(0, 0)


def decode(tile):
    a, b, c, d = tile.images
    if b == d:
        kind, across = "atTop", difference(c, d)
    elif c == a:
        kind, across = "atBottom", difference(b, a)
    else:
        kind, across = "opposite", difference(b, a)
    return Placement(kind, a, across, difference(d, a))


def verify_layout(m, tiles):
    if m < 2 or m % 2:
        raise ValueError("expected a positive even mesh")
    required = {frozenset(square(axis, side, i, j))
                for axis, side, i, j in product(range(3), (0, m), range(m), range(m))}
    previous = None
    count = 0
    for tile in tiles:
        p = decode(tile)
        # Integer orthonormal axes extend to a 3-D affine isometry using their cross product.
        if (sum(x*x for x in p.across), sum(x*x for x in p.up),
                sum(a*b for a,b in zip(p.across, p.up))) != (1, 1, 0):
            raise ValueError("invalid coordinate frame")
        a, d = p.edge("in")
        b, c = p.edge("out")
        if (a,b,c,d) != tile.images or (previous is not None and (a,d) != previous):
            raise ValueError("incompatible ordered endpoints")
        if p.kind == "opposite":
            required.discard(frozenset((a,b,c,d)))
        previous = b, c
        count += 1
    if required or count != 6*m*m + 12*m - 8:
        raise ValueError("missing face square or incorrect length")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("meshes", type=int, nargs="+")
    for mesh in parser.parse_args().meshes:
        length = verify_layout(mesh, wrapping(mesh))
        print(f"mesh {mesh}: {length} affine placements, every seam and grid square checked")


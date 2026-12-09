"""Conservative noise for unit-volume finite-volume cells with closed boundaries."""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from itertools import product
from math import fsum, isfinite, sqrt
from random import Random
from time import perf_counter


@dataclass(frozen=True)
class Face:
    tail: int
    head: int
    weight: float = 1.0

    def sign(self, cell: int) -> int:
        return int(cell == self.head) - int(cell == self.tail)

    def variance(self, density: Sequence[float]) -> float:
        return self.weight * (density[self.tail] + density[self.head])


def conservative_increment(
    density: Sequence[float], faces: Sequence[Face], brownian: Sequence[float]
) -> list[float]:
    """Use independent increments of variance dt, once per oriented interior face."""
    if any(not isfinite(x) or x < 0 for x in density):
        raise ValueError("density must be finite and nonnegative")
    result = [0.0] * len(density)
    for face, increment in zip(faces, brownian, strict=True):
        if not (0 <= face.tail < len(density) and 0 <= face.head < len(density)):
            raise ValueError("face endpoint is outside the cell array")
        if face.tail == face.head or face.weight < 0 or not isfinite(face.weight):
            raise ValueError("face endpoints must differ and its weight must be finite and nonnegative")
        if not isfinite(increment):
            raise ValueError("Brownian increment must be finite")
        flux = sqrt(face.variance(density)) * increment
        result[face.tail] -= flux
        result[face.head] += flux
    return result


def face_mixed_coefficient(density: Sequence[float], e: Face, f: Face) -> float:
    """Scalar factor of incidence column e in the directional derivative D V_e[V_f]."""
    if e.weight == 0:
        return 0.0
    root = sqrt(e.variance(density))
    if root == 0:
        raise ValueError("this directional derivative uses strictly positive face variance")
    shared_sign = f.sign(e.tail) + f.sign(e.head)
    return e.weight * sqrt(f.variance(density)) * shared_sign / (2 * root)


def conservative_milstein(
    density: Sequence[float], faces: Sequence[Face], iterated: Mapping[tuple[int, int], float]
) -> list[float]:
    """Accumulate D V_e[V_f] times the supplied ordered Itô integral I_(f,e)."""
    result = [0.0] * len(density)
    for (f, e), integral in iterated.items():
        sink = faces[e]
        flux = integral * face_mixed_coefficient(density, sink, faces[f])
        result[sink.tail] -= flux
        result[sink.head] += flux
    return result


def pointwise_milstein(increment: float, variance_rate: float, dt: float) -> float:
    """Second-order increment for a cell driven by sqrt(density) times an additive driver."""
    return (increment**2 - dt * variance_rate) / 4


def exact_two_face_moments() -> tuple[list[float], list[list[float]]]:
    """Enumerate centered unit-variance signs for a two-face covariance check."""
    density = [1.0, 3.0, 6.0]
    faces = [Face(0, 1), Face(1, 2)]
    increments = [conservative_increment(density, faces, z) for z in product((-1, 1), repeat=2)]
    mean = [fsum(x[i] for x in increments) / 4 for i in range(3)]
    covariance = [[fsum(x[i] * x[j] for x in increments) / 4 for j in range(3)] for i in range(3)]
    return mean, covariance


def main() -> None:
    mean, covariance = exact_two_face_moments()
    print(f"Three cells, two faces. Mean {mean}. Covariance {covariance}.")

    density = [0.5, 0.5, 0.5]
    faces = [Face(0, 1), Face(1, 2)]
    print(f"Cell 0 of D V_0[V_1] = {-face_mixed_coefficient(density, faces[0], faces[1]):g}.")
    print(f"Cell 0 of D V_1[V_0] = {faces[1].sign(0) * face_mixed_coefficient(density, faces[1], faces[0]):g}.")

    density = [0.05, 0.95]
    faces = [Face(0, 1)]
    step = conservative_increment(density, faces, [0.2])
    updated = [x + delta for x, delta in zip(density, step, strict=True)]
    print(f"Two cells. A positive 0.2 draw updates [0.05, 0.95] to {[round(x, 10) for x in updated]}.")

    width = 64
    density = [0.5 + (i % width) / width for i in range(width**2)]
    faces = [Face(i, i + 1) for i in range(width**2) if i % width < width - 1]
    faces += [Face(i, i + width) for i in range(width * (width - 1))]
    rng = Random(448123)
    dt = 0.01
    start = perf_counter()
    mass_residuals = []
    for _ in range(40):
        z = [rng.gauss(0, sqrt(dt)) for _ in faces]
        mass_residuals.append(abs(fsum(conservative_increment(density, faces, z))))
    print(f"Closed {width} x {width} grid, {len(faces)} faces, 40 increments in "
          f"{perf_counter() - start:.3f} s. Largest absolute mass residual {max(mass_residuals):.3g}.")


if __name__ == "__main__":
    main()

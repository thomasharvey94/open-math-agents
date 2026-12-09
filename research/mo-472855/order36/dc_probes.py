"""Find orthogonal calibration probes sensitive to a uniform scene."""
from itertools import product
import json
from census import flat_masks, latin_hadamard


def shift(mask, dr, dc):
    return sum(((mask >> (6 * r + c)) & 1) << (6 * ((r + dr) % 6) + (c + dc) % 6)
               for r, c in product(range(6), repeat=2))


def signed_overlap(a, b):
    return 36 - 2 * (a ^ b).bit_count()


def cyclic_dc_orbit():
    square = [[(r + c) % 6 for c in range(6)] for r in range(6)]
    matrix = latin_hadamard(square)
    full = (1 << 36) - 1
    for x, y in flat_masks(matrix):
        if x.bit_count() == 24:
            x, y = x ^ full, y ^ full
        if x.bit_count() != 12:
            continue
        offsets = list(product(range(0, 6, 2), repeat=2))
        orbit = [shift(x, r, c) for r, c in offsets]
        if all(signed_overlap(x, z) == 0 for z in orbit[1:]):
            return {"input_masks": [format(z, "09x") for z in orbit],
                    "output_masks": [format(shift(y, r, c), "09x") for r, c in offsets]}
    raise ValueError("no orbit satisfies the nine-probe condition")


if __name__ == "__main__":
    print(json.dumps(cyclic_dc_orbit(), indent=2))

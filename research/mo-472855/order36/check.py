"""Check the published counts, nine-mask certificate and arbitrary column signs."""
import json
from itertools import combinations
from pathlib import Path

from census import flat_masks, latin_hadamard, summary
from compare import representatives


def main():
    here = Path(__file__).resolve().parent
    counts = json.loads((here / "census.json").read_text(encoding="utf-8-sig"))
    for index, square in representatives():
        got = summary(latin_hadamard(square))
        assert json.loads(json.dumps(got)) == counts[str(index)]
    square = [[(r + c) % 6 for c in range(6)] for r in range(6)]
    matrix = latin_hadamard(square)
    certificate = json.loads((here / "nine-masks.json").read_text(encoding="utf-8-sig"))
    probes = [int(x, 16) for x in certificate["input_masks"]]
    outputs = [int(y, 16) for y in certificate["output_masks"]]
    assert len(probes) == len(outputs) == 9
    assert all(x.bit_count() == 12 for x in probes)
    assert all((a ^ b).bit_count() == 18 for a, b in combinations(probes, 2))
    for x, y in zip(probes, outputs):
        for i, row in enumerate(matrix):
            dot = sum(a * (1 - 2 * ((x >> j) & 1)) for j, a in enumerate(row))
            assert dot == 6 * (1 - 2 * ((y >> i) & 1))
    # An arbitrary mix of row/column sign changes must transport the entire set.
    row_changes, col_changes = 0xABCDE0123, 0x92861C4EF
    changed = [[a * (-1 if ((row_changes >> i) ^ (col_changes >> j)) & 1 else 1)
                for j, a in enumerate(row)] for i, row in enumerate(matrix)]
    full = (1 << 36) - 1
    def canonical(x, y):
        return (x, y) if x & 1 == 0 else (x ^ full, y ^ full)
    expected = {canonical(x ^ col_changes, y ^ row_changes) for x, y in flat_masks(matrix)}
    assert expected == {canonical(x, y) for x, y in flat_masks(changed)}
    print("Verified all 12 censuses, every entry of nine optimal probes, and sign invariance.")


if __name__ == "__main__":
    main()

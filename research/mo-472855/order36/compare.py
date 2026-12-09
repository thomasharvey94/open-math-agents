"""Reproduce the calibration-mask census for the twelve Latin-square main classes."""
import json
from pathlib import Path

from census import latin_hadamard, summary


def representatives():
    source = Path(__file__).with_name("latin_mc6.txt")
    for index, line in enumerate(source.read_text(encoding="ascii").splitlines(), 1):
        digits = [int(ch) for ch in line.strip()]
        yield index, [digits[j:j + 6] for j in range(0, 36, 6)]


if __name__ == "__main__":
    result = {str(index): summary(latin_hadamard(square)) for index, square in representatives()}
    print(json.dumps(result, indent=2))

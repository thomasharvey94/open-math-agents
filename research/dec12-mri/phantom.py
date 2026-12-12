"""Two synthetic 2-D MRI objects and a test for a folded sampling mask.

Python 3.10+ with NumPy. The centered objects use unshifted Fourier row indices.
"""
from argparse import ArgumentParser
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def pair(n=64):
    """Return a reference disk plus a thirteen-cell insert at two locations."""
    if type(n) is not int or n < 16 or n % 4:
        raise ValueError("Use a multiple of four at least 16.")
    y, x = np.indices((n, n))
    base = ((x-n//2)**2 + (y-n//2)**2 < (n//2-1)**2).astype(float)
    spot = ((x-n//2)**2 + (y-n//4)**2 <= 4).astype(float)
    return base + spot, base + np.roll(spot, n//2, axis=0)


def transform(image):
    return np.fft.fft2(image, norm="ortho")


def folded(image):
    spectrum = transform(image)
    spectrum[1::2] = 0
    return np.fft.ifft2(spectrum, norm="ortho")


def analytic_gap(n, k):
    """Independent formula from column support sizes 1, 3, 5, 3, 1."""
    if k % 2 == 0:
        return 0.
    t = 2*np.pi*k/n
    short = 1+2*np.cos(t)
    middle = short+2*np.cos(2*t)
    return float(2*np.sqrt((2+2*short**2+middle**2)/n))


def ambiguity(n=64, k=1):
    """A nonzero difference which even lines and the extra odd line miss.

    The sequence 1, -2 cos(t), 1 annihilates the added frequency.
    """
    if type(n) is not int or n < 16 or n % 4 or type(k) is not int or not 0 < k < n or k % 2 != 1:
        raise ValueError("Need n divisible by four, n >= 16, and 0 < odd k < n")
    delta = np.zeros((n, n), dtype=float)
    delta[n//4-1:n//4+2, n//2] = [1, -2*np.cos(2*np.pi*k/n), 1]
    delta -= np.roll(delta, n//2, axis=0)
    return 0.5+delta/4, 0.5-delta/4


def samples(line):
    return [[float(z.real), float(z.imag)] for z in line]


def result(n=64):
    a, b = pair(n)
    fa, fb = transform(a), transform(b)
    gap = np.linalg.norm(fa-fb, axis=1)
    expected = [analytic_gap(n, k) for k in range(n)]
    np.testing.assert_allclose(gap, expected, atol=1e-12, rtol=1e-12)
    return dict(n=n, center_x=n//2, center_y=[n//4, 3*n//4],
                radius=2, base_radius=n//2-1, gap=expected, extra_line=1,
                threshold=expected[1]/2, samples=[samples(fa[1]), samples(fb[1])])


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help="Refresh phantom.json")
    group.add_argument("--verify", action="store_true", help="Check the saved result")
    args = parser.parse_args()
    model = result()
    target = HERE / "phantom.json"
    if args.write:
        target.write_text(json.dumps(model, indent=2, allow_nan=False)+"\n", encoding="utf-8")
    if args.verify:
        saved = json.loads(target.read_text(encoding="utf-8"))
        if set(model) != set(saved):
            raise ValueError("Unexpected report fields")
        for key in model:
            np.testing.assert_equal(np.shape(saved[key]), np.shape(model[key]))
            np.testing.assert_allclose(saved[key], model[key], rtol=1e-12, atol=1e-12)
    print("Measured even lines:", model["n"]//2)
    print("Difference on all even lines: 0 (analytic)")
    print("Line 1 L2 gap:", model["gap"][1])
    print("Per-line L2 noise must be strictly below", model["threshold"])
    a,b = ambiguity()
    print("Alternative pair, largest absolute missed residual:",
          np.abs((transform(a)-transform(b))[[1,*range(0,64,2)]]).max())


if __name__ == "__main__":
    main()

"""Verify strict ordered eigenvalue inequalities for D=16 or D=32.

Usage: python certify.py         # check the bundled witness with integer arithmetic
       python certify.py --replay    # regenerate and check without saving a witness
       python certify.py --generate  # regenerate witness (requires mpmath)
"""

import argparse
import gzip
import json
from pathlib import Path

from exact_interval import Interval, set_precision, sin_nonnegative


SETTINGS = {16: (220, 400, 300_000, 500), 32: (420, 1600, 5_000_000, 2000)}


def configure(dimension):
    global D, DIGITS, T_NORM, REMAINDER, DELTA_NORM, UNIT, PI, ZERO, WITNESS, FIRST
    D = dimension
    DIGITS, T_NORM, REMAINDER, DELTA_NORM = SETTINGS[D]
    UNIT = 10**DIGITS
    PI = set_precision(DIGITS)
    ZERO = Interval.integer(0)
    WITNESS = Path(__file__).with_name("witness.json" if D == 16 else "witness32.json.gz")
    FIRST = D.bit_length()

    # The row-sum perturbation constants must cover every lag and n ≥ FIRST+1.
    angle = PI * Interval.integer(D-1)
    small = angle / Interval.integer(2**(FIRST+1))
    slope = angle.square() / Interval.integer(6)
    remainder = angle.square().square() / Interval.integer(20)
    largest_t = Interval.rational(1, 4**(FIRST+1))
    assert small.hi < UNIT
    assert slope.hi < T_NORM*UNIT
    assert remainder.hi < REMAINDER*UNIT
    assert (Interval.integer(T_NORM) + Interval.integer(REMAINDER)*largest_t).hi < DELTA_NORM*UNIT


def toeplitz(lags):
    return [[lags[abs(i-j)] for j in range(D)] for i in range(D)]


def parity_blocks(matrix):
    """Restrict a centrosymmetric matrix to the reflection-even and odd spaces."""
    half = range(D//2)
    even = [[matrix[i][j] + matrix[i][D-1-j] for j in half] for i in half]
    odd = [[matrix[i][j] - matrix[i][D-1-j] for j in half] for i in half]
    return even, odd


def matrices():
    angles = [PI * Interval.integer(k) for k in range(D)]
    baseline_lags = [Interval.rational(1, D)] + [
        sin_nonnegative(angle / Interval.integer(D)) / angle for angle in angles[1:]
    ]
    slope_lags = [a * angle.square() / Interval.integer(6) for a, angle in zip(baseline_lags, angles)]
    return angles, toeplitz(baseline_lags), toeplitz(slope_lags)


def periodic(angles, baseline, n):
    period = Interval.integer(2**n)
    return toeplitz([baseline[0][0]] + [
        baseline[0][k] * (angles[k] / period) / sin_nonnegative(angles[k] / period)
        for k in range(1, D)
    ])


def dot(left, right):
    return sum((x*y for x, y in zip(left, right, strict=True)), ZERO)


def matvec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def spot_witness(raw):
    value = int(raw)
    return Interval(value, value)


def baseline_certificate(baseline, slope, witnesses):
    """Isolate every baseline eigenvalue and bound the gaps and slopes from below."""
    assert len(witnesses) == D
    enclosures = []
    evidence = []
    for load in witnesses:
        lam = spot_witness(load[0])
        vector = [spot_witness(entry) for entry in load[1:]]
        assert len(vector) == D
        norm_squared = sum((value.square() for value in vector), ZERO)
        assert norm_squared.lo >= UNIT//4
        residual = [(x-lam*v).abs_upper() for x, v in zip(matvec(baseline, vector), vector)]
        # For the unit-normalized vector, the residual 2-norm is ≤ 2 times its raw 1-norm.
        error = 2 * sum(residual)
        enclosures.append((lam.lo-error, lam.hi+error))
        rayleigh = dot(vector, matvec(slope, vector)) / norm_squared
        evidence.append((error, rayleigh))
    gap = min(right[0]-left[1] for left, right in zip(enclosures[:-1], enclosures[1:], strict=True))
    assert gap > 0, "baseline eigenvalues were not separated"
    magnitudes = []
    for i, (error, rayleigh) in enumerate(evidence):
        assert error < gap
        # On the complement of the isolated eigenvector, the residual operator has
        # singular value ≥ gap-error. Normalizing and choosing its sign costs at most 2β.
        beta = Interval.rational(error, gap-error)
        uncertainty = (Interval.integer(4*T_NORM) * beta).hi
        lo = rayleigh.lo-uncertainty
        hi = rayleigh.hi+uncertainty
        if i == D-1:
            assert lo > 0, "largest eigenvalue slope not certified positive"
            magnitudes.append(lo)
        else:
            assert hi < 0, f"eigenvalue {i} slope not certified negative"
            magnitudes.append(-hi)
    floor = min(magnitudes)
    return enclosures, Interval(gap, gap), Interval(floor, floor)


def tail_first(gap, slope_floor):
    """Find the first n where the theorem's uniform perturbation estimates suffice."""
    n = FIRST+1
    constant = Interval.integer(REMAINDER) + Interval.integer(2*DELTA_NORM**2) / gap
    while True:
        t = Interval.rational(1, 4**n)
        if (t * Interval.integer(4*DELTA_NORM)).hi <= gap.lo and (t*constant).hi < slope_floor.lo:
            return n
        n += 1
        if n > DIGITS:
            raise ArithmeticError("tail needs more interval precision")


def negative_inertia(matrix, split):
    """Certified Sylvester inertia by symmetric elimination with nonzero pivots."""
    area = [row.copy() for row in matrix]
    size = len(matrix)
    for i in range(size):
        area[i][i] = area[i][i]-split
    negative = 0
    for k in range(size):
        pivot = area[k][k]
        if pivot.lo <= 0 <= pivot.hi:
            raise ArithmeticError(f"uncertified LDL pivot {k}")
        negative += pivot.hi < 0
        for i in range(k+1, size):
            ratio = area[i][k] / pivot
            for j in range(i, size):
                value = area[j][i] - ratio * area[j][k]
                area[i][j] = value
                area[j][i] = value
    return negative


def verify(certificate):
    assert certificate["dimension"] == D and certificate["digits"] == DIGITS
    angles, baseline, slope = matrices()
    baseline_roots, gap, slope_floor = baseline_certificate(baseline, slope, certificate["baseline"])
    start = tail_first(gap, slope_floor)
    finite = certificate["finite"]
    assert list(map(int, finite)) == list(range(FIRST, start)), "finite witnesses do not reach the tail"
    for key, splits in finite.items():
        n = int(key)
        assert len(splits) == D
        other_blocks = parity_blocks(periodic(angles, baseline, n))
        for i, raw in enumerate(splits):
            split = spot_witness(raw)
            nb = sum(negative_inertia(block, split) for block in other_blocks)
            a_low, a_high = baseline_roots[i]
            if i == D-1:
                assert a_high < split.lo and nb <= i, (n, i, nb)
            else:
                assert split.hi < a_low and i < nb, (n, i, nb)
    def decade_floor(value):
        return len(str(value.lo))-1-DIGITS

    print(f"Verified D={D} for every integer n >= {FIRST}.")
    print(f"{len(finite)*D} inertia comparisons cover {FIRST} <= n < {start}.")
    print(f"Perturbation certificate covers n >= {start}.")
    print(f"Baseline gaps >= 10^{decade_floor(gap)}, absolute slopes >= 10^{decade_floor(slope_floor)}.")


def generate():
    import mpmath as mp

    mp.mp.dps = DIGITS-20

    def quantize(x):
        return str(int(mp.nint(x * mp.mpf(UNIT))))

    def eigensystem(n=None, vectors=False):
        size = mp.mpf(D)
        divisor = mp.mpf(2**n) if n is not None else None

        def lag(k):
            if k == 0:
                return 1/size
            b = mp.pi*k
            return mp.sin(b/size)/b if divisor is None else mp.sin(b/size)/(divisor*mp.sin(b/divisor))
        matrix = toeplitz([lag(k) for k in range(D)])
        if vectors:
            return mp.eigsy(mp.matrix(matrix))
        return sorted(value for block in parity_blocks(matrix)
                      for value in mp.eigsy(mp.matrix(block), eigvals_only=True))

    values, vectors = eigensystem(vectors=True)
    baseline = [[quantize(values[i]), *(quantize(vectors[j,i]) for j in range(D))] for i in range(D)]
    _, matrix, slope = matrices()
    _, gap, slope_floor = baseline_certificate(matrix, slope, baseline)
    start = tail_first(gap, slope_floor)
    finite = {}
    for n in range(FIRST, start):
        other = eigensystem(n)
        finite[str(n)] = [quantize((values[i]+other[i])/2) for i in range(D)]
    return {"dimension": D, "digits": DIGITS, "baseline": baseline, "finite": finite}


def main():
    if not __debug__:
        raise RuntimeError("run the certificate checker with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", type=int, choices=SETTINGS, default=16)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--generate", action="store_true")
    modes.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    configure(args.dimension)
    if args.generate or args.replay:
        witness = generate()
        verify(witness)
        if args.generate:
            data = (json.dumps(witness, separators=(",", ":"))+"\n").encode("ascii")
            WITNESS.write_bytes(gzip.compress(data, mtime=0) if WITNESS.suffix == ".gz" else data)
    else:
        data = WITNESS.read_bytes()
        verify(json.loads(gzip.decompress(data) if WITNESS.suffix == ".gz" else data))


if __name__ == "__main__":
    main()

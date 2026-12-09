"""Replay one-sided rank-one fitting on UCI Gas Sensor Array Drift batch 1."""

import argparse
import hashlib
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt
from pathlib import Path
from zipfile import ZipFile

import numpy as np


UCI_URL = "https://archive.ics.uci.edu/static/public/224/gas+sensor+array+drift+dataset.zip"
CALIBRATION_SCALE = 10**12
CERTIFICATE_SCALE = 10**10


def batch_one(path):
    with ZipFile(path) as archive:
        rows = archive.read("Dataset/batch1.dat").decode("ascii").splitlines()
    data = []
    for line in rows:
        if not line.strip():
            continue
        indexed = dict(term.split(":") for term in line.split()[1:])
        row = [Fraction(indexed[str(feature)]) * 10**6 for feature in range(1, 129, 8)]
        if any(value.denominator != 1 for value in row):
            raise ValueError("expected decimal readings at resolution 1e-6")
        data.append([int(value) for value in row])
    return list(map(list, zip(*data)))


def round_scaled_sqrt_ratio(numerator, squared_denominator):
    """Round numerator/sqrt(squared_denominator) to nearest integer, ties away from zero."""
    squared_numerator = numerator**2
    base = isqrt(squared_numerator // squared_denominator)
    if 4 * squared_numerator >= (2 * base + 1)**2 * squared_denominator:
        base += 1
    return base if numerator >= 0 else -base


def calibration_matrix(readings, remove_common_mode):
    n = len(readings[0])
    calibrated = []
    for channel in readings:
        total = sum(channel)
        centered = [n * value - total for value in channel]
        squared_norm = sum(value**2 for value in centered)
        calibrated.append([
            round_scaled_sqrt_ratio(CALIBRATION_SCALE * value, squared_norm)
            for value in centered
        ])
    if not remove_common_mode:
        return calibrated, CALIBRATION_SCALE
    m = len(calibrated)
    common = [sum(column) for column in zip(*calibrated)]
    return [[m * value - offset for value, offset in zip(row, common)]
            for row in calibrated], m * CALIBRATION_SCALE


def integer_gram(data):
    return [[sum(a * b for a, b in zip(left, right)) for right in data] for left in data]


def projected_power(Q, initial, shift=0):
    vector = np.array(initial, dtype=float)
    vector /= np.linalg.norm(vector)
    for step in range(1, 20001):
        target = np.maximum(Q @ vector + shift * vector, 0)
        norm = np.linalg.norm(target)
        if norm == 0.0:
            return vector, step
        target /= norm
        if np.linalg.norm(target - vector) < 1e-13:
            return target, step
        vector = target
    raise ArithmeticError("projected iteration exceeded the step limit")


def positive_definite(matrix):
    """Check Sylvester's criterion with fraction-free leading minors."""
    work = [row[:] for row in matrix]
    previous = 1
    for k in range(len(work)):
        pivot = work[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(work)):
            for j in range(i, len(work)):
                numerator = pivot * work[i][j] - work[i][k] * work[k][j]
                quotient, remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("inexact fraction-free elimination")
                work[i][j] = quotient
                work[j][i] = quotient
        previous = pivot
    return True


def rational_loading(Q, denominator, direction):
    weights = [max(0, round(float(value) * CALIBRATION_SCALE)) for value in direction]
    norm_squared = sum(value**2 for value in weights)
    if not norm_squared:
        raise ValueError("positive candidate required")
    times_weights = [sum(a * b for a, b in zip(row, weights)) for row in Q]
    lower = Fraction(sum(a * b for a, b in zip(times_weights, weights)),
                     denominator * norm_squared)
    return weights, times_weights, lower


def certified_gain(Q, denominator, direction):
    """Use X≥Q entrywise and an exact PSD test to bound the constrained Rayleigh gain."""
    weights, times_weights, lower = rational_loading(Q, denominator, direction)
    support = {i for i, value in enumerate(weights) if value}
    common = sum(weights)
    B = [[entry * common for entry in row] for row in Q]
    for i in range(len(B)):
        if i not in support:
            increment = max(0, -times_weights[i])
            for j in support:
                B[i][j] += increment
                B[j][i] += increment
    B_denominator = denominator * common
    grid_lower = lower * CERTIFICATE_SCALE
    upper_grid = -(-grid_lower.numerator // grid_lower.denominator)
    for slack in [1, 10, 100, 1000, 10000]:
        multiplier = upper_grid + slack
        test = [[(multiplier * B_denominator if i == j else 0) - CERTIFICATE_SCALE * B[i][j]
                 for j in range(len(B))] for i in range(len(B))]
        if positive_definite(test):
            return lower, Fraction(multiplier, CERTIFICATE_SCALE)
    raise ArithmeticError("candidate has no sufficiently tight certificate with this majorant")


def decimal(value):
    with localcontext() as ctx:
        ctx.prec = 20
        return format(Decimal(value.numerator) / Decimal(value.denominator), ".14f")


def outward(value, upper):
    scale = 10**12
    scaled = value * scale
    rounded = (-(-scaled.numerator // scaled.denominator) if upper else
               scaled.numerator // scaled.denominator)
    return decimal(Fraction(rounded, scale))


def replay(readings, remove_common_mode):
    data, scale = calibration_matrix(readings, remove_common_mode)
    G = integer_gram(data)
    denominator = scale**2
    Q = np.asarray(G, dtype=float) / denominator
    starts = np.concatenate([np.eye(len(Q)), np.ones((1, len(Q)))])
    runs = [projected_power(Q, start) for start in starts]
    gains = [float(vector @ Q @ vector) for vector, _ in runs]
    best, worst = int(np.argmax(gains)), int(np.argmin(gains))
    lower, upper = certified_gain(G, denominator, runs[best][0])
    total = Fraction(sum(G[i][i] for i in range(len(G))), denominator)
    print("common-mode removed:", remove_common_mode)
    print("  certified optimal squared error:", outward(total - upper, False),
          outward(total - lower, True))
    print("  certified optimal gain:", outward(lower, False), outward(upper, True))
    print("  best heuristic sensor support (1-based):",
          list((np.flatnonzero(runs[best][0] > 1e-10) + 1).tolist()))
    print("  largest unconstrained singular value squared:", np.linalg.eigvalsh(Q)[-1])
    for shift in (0., 1., 10.):
        candidate, steps = projected_power(Q, starts[worst].copy(), shift)
        _, _, gain = rational_loading(G, denominator, candidate)
        loss = total - gain
        print(f"  shift {shift:g}, start {worst + 1}, steps {steps}, squared error "
              f"[{outward(loss, False)}, {outward(loss, True)}]")
    return lower, upper


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=f"Benchmark download: {UCI_URL}")
    parser.add_argument("zip", type=Path, help="UCI dataset 224 archive")
    args = parser.parse_args()
    print("Archive SHA-256:", hashlib.sha256(args.zip.read_bytes()).hexdigest())
    readings = batch_one(args.zip)
    print("sensor channels:", len(readings), "exposures:", len(readings[0]))
    for common_mode in (False, True):
        lower, upper = replay(readings, common_mode)
        assert 0 <= upper - lower < Fraction(2, CERTIFICATE_SCALE)


if __name__ == "__main__":
    main()

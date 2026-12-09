"""Calibration with 144 complement-paired flat orthogonal masks."""

from math import isqrt

import numpy as np


def paley12():
    """Build a normalized order-12 Hadamard matrix over the field modulo 11."""
    residues = {x * x % 11 for x in range(1, 11)}
    character = [0] + [1 if x in residues else -1 for x in range(1, 11)]
    matrix = np.ones((12, 12), dtype=np.int64)
    for i in range(11):
        for j in range(11):
            matrix[i + 1, j + 1] = character[(i - j) % 11] - (i == j)
    return matrix


def flat_masks(hadamard):
    """Return the input masks and their output masks, oriented to positive output sums."""
    h = hadamard.shape[0]
    input_masks = []
    output_masks = []
    for shift in range(h):
        permutation = (np.arange(h) + shift) % h
        inverse = np.argsort(permutation)
        for row in hadamard:
            inputs = hadamard.T[:, permutation] * row[permutation]
            outputs = hadamard[:, inverse].T * row[:, None]
            orientation = 1 if outputs.sum() > 0 else -1
            input_masks.append(orientation * inputs)
            output_masks.append(orientation * outputs)
    return np.array(input_masks), np.array(output_masks)


def calibration_frame():
    """Return a 144×144 flat orthogonal frame in mask-by-pixel order."""
    _, outputs = flat_masks(paley12())
    return outputs.reshape((144, 144))


def _decoder(frame, totals, repair_single_loss):
    d = len(frame)
    if (frame.shape != (d, d) or totals.shape != (d,) or
            not np.all(np.isfinite(totals)) or np.any(totals < 0)):
        raise ValueError("expected a square mask frame and one nonnegative total per pair")
    observed = totals > 0
    missing = np.flatnonzero(~observed)
    weights = frame.T.astype(float) / d
    weights[:, missing] = 0
    offset = np.zeros(d)
    if repair_single_loss and len(missing):
        h = isqrt(d)
        if len(missing) != 1 or h * h != d or not np.all(frame.sum(axis=1) == h):
            raise ValueError("repair requires one lost pair and a frame with row sums sqrt(d)")
        lost = frame[missing[0]]
        weights[:, observed] -= lost[:, None] / d
        offset = lost / h
    return weights, offset


def reconstruct(frame, plus, minus, *, repair_single_loss=False):
    """Reconstruct a normalized scene; a pair with zero photons is treated as lost."""
    plus, minus = np.asarray(plus, dtype=float), np.asarray(minus, dtype=float)
    if plus.shape != minus.shape or np.any(plus < 0) or np.any(minus < 0):
        raise ValueError("expected matched, nonnegative counts")
    totals = plus + minus
    weights, offset = _decoder(frame, totals, repair_single_loss)
    contrast = np.divide(plus - minus, totals, out=np.zeros_like(totals, dtype=float),
                         where=totals > 0)
    return offset + weights @ contrast


def conditional_moments(frame, profile, totals, *, imbalance=0.0, repair_single_loss=False):
    """Return the model's conditional reconstruction mean and pixel variances."""
    profile, totals, imbalance = map(np.asarray, (profile, totals, imbalance))
    if (profile.shape != (len(frame),) or np.any(profile < 0) or
            not np.isclose(profile.sum(), 1, atol=1e-14, rtol=0)):
        raise ValueError("profile must be a nonnegative vector with unit sum")
    if (imbalance.shape not in ((), profile.shape) or
            not np.all(np.isfinite(imbalance)) or np.any(np.abs(imbalance) >= 1)):
        raise ValueError("relative within-pair gain imbalance must have magnitude below one")
    weights, offset = _decoder(frame, totals, repair_single_loss)
    ideal = np.clip(frame @ profile, -1, 1)
    contrast = (ideal + imbalance) / (1 + ideal * imbalance)
    variances = np.divide(1 - contrast**2, totals, out=np.zeros_like(totals, dtype=float),
                          where=totals > 0)
    return offset + weights @ contrast, (weights**2) @ variances

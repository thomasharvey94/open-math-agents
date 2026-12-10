"""Replay held-out lag-filter threshold certificates on CWRU record 105."""

import hashlib
import math
import sys
from pathlib import Path

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view
from scipy.io import loadmat


EXPECTED = "f80b0ea04fd06b372a0eaec7c056543ea37e4bb4727a5b173d2a5bacd2aa9cab"
LAGS = 4
TRAIN_SAMPLES = 32768
SAMPLE_SCALE = 4096
FILTER_SCALE = 256


def summarize(windows, taps, threshold, block_size):
    groups = len(windows) // block_size
    counts = dict(energy_clear=0, centered_clear=0, both_clear=0, certain_alarm=0, true_alarm=0)
    cutoff = threshold * threshold
    for block in windows[:groups * block_size].reshape(groups, block_size, LAGS):
        gram = block.T @ block
        component_sums = block.sum(axis=0)
        total = int(component_sums @ taps)
        energy = int(taps @ gram @ taps)
        # The comparisons below use Python integers; equality with the threshold is clear.
        m = block_size
        gap = m * threshold - abs(total)
        centered_clear = gap >= 0 and (m - 1) * (m * energy - total**2) <= gap**2
        energy_clear = energy <= cutoff
        certain_alarm = energy > m * cutoff
        direct = block @ taps
        assert total == sum(map(int, direct))
        assert energy == sum(int(a) ** 2 for a in direct)
        alarm = int(np.max(np.abs(direct))) > threshold
        assert not ((energy_clear or centered_clear) and alarm)
        assert not (certain_alarm and not alarm)
        counts["energy_clear"] += energy_clear
        counts["centered_clear"] += centered_clear
        counts["both_clear"] += energy_clear or centered_clear
        counts["certain_alarm"] += certain_alarm
        counts["true_alarm"] += alarm
    return groups, counts


def replay(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == EXPECTED
    raw = loadmat(path)["X105_DE_time"].ravel()
    x = np.rint(raw * SAMPLE_SCALE).astype(np.int64)
    training = sliding_window_view(x[:TRAIN_SAMPLES], LAGS)
    testing = sliding_window_view(x[TRAIN_SAMPLES:], LAGS)
    values, vectors = np.linalg.eigh((training.T @ training).astype(np.float64))
    assert values[1] > values[0] * 1.01
    direction = vectors[:, 0]
    if direction[np.argmax(np.abs(direction))] < 0:
        direction = -direction
    taps = np.rint(direction * FILTER_SCALE).astype(np.int64)
    upper = int(np.max(np.abs(x))) * sum(abs(int(t)) for t in taps)
    assert 32 * upper**2 < 2**63 - 1
    magnitudes = np.sort(np.abs(training @ taps))
    threshold = int(magnitudes[math.ceil(999 * len(magnitudes) / 1000) - 1])
    print("samples:", len(raw), "training windows:", len(training), "test windows:", len(testing))
    print("integer taps:", list(map(int, taps)), "fixed training threshold:", threshold)
    for m in (8, 16, 32):
        groups, counts = summarize(testing, taps, threshold, m)
        print("block", m, "groups", groups, counts)


if __name__ == "__main__":
    replay(Path(sys.argv[1]))

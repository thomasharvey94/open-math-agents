"""Compare tagged wavelet and time-domain repairs on CWRU accelerometer data."""

import argparse
import hashlib
from pathlib import Path

import numpy as np
from scipy.io import loadmat


RECORDS = {
    97: "16bf48babcf1c7ac224bc1a81cd9eafdb27e42d5cf559761907e067e8eeadf3c",
    105: "f80b0ea04fd06b372a0eaec7c056543ea37e4bb4727a5b173d2a5bacd2aa9cab",
}
SCALES = np.array([0.75, 1.5, 3, 6, 12, 24, 24])


def circular_distance(t, length):
    return (t + length // 2) % length - length // 2


def bank(length, morlet=False):
    offset = circular_distance(np.arange(length), length)
    u = offset[None, :] / SCALES[:, None]
    gaussian = np.exp(-u*u / 2)
    if morlet:
        kernels = gaussian * (np.exp(5j*u) - np.exp(-12.5))
    else:
        kernels = gaussian * (1 - u*u)
    kernels[-1] = gaussian[-1]
    kernels /= np.sqrt(SCALES[:, None])
    return np.concatenate((np.fft.fft(kernels), np.full((1, length), 0.35)))


def analyze(signal, filters):
    return np.fft.ifft(filters * np.fft.fft(signal))


def synthesize(coefficients, filters, gain_squared):
    return np.fft.ifft(np.sum(filters.conj() * np.fft.fft(coefficients), axis=0) / gain_squared)


def interpolate(signal, masked):
    time = np.arange(len(signal))
    clean, = np.where(~masked)
    if len(clean) < 2 or masked[0] or masked[-1]:
        raise ValueError("interpolation needs clean endpoints and at least two clean samples")
    return np.interp(time, clean, signal[clean])


def edit_mask(length, locations, amplitudes, tolerance):
    # Allow one equal share of the total leakage budget to each modeled spike.
    amplitude = np.max(np.abs(amplitudes))
    peak_bound = 4 * amplitude * len(locations) / np.sqrt(SCALES)
    radii = 2 * SCALES * np.sqrt(np.maximum(0, np.log(peak_bound / tolerance)))
    distance = np.abs(circular_distance(np.arange(length)[:, None] - locations, length))
    min_distance = np.min(distance, axis=1)
    bands = min_distance[None, :] <= np.ceil(radii[:, None])
    return np.concatenate((bands, (min_distance == 0)[None, :]))


def frozen_samples(observed, locations, edited, filters, gain_squared):
    """Least-squares fit to the edited bank with all untagged samples fixed."""
    partial = observed.copy()
    partial[locations] = 0
    residual = edited - analyze(partial, filters)
    kt = locations[:, None] - locations[None, :]
    gram = np.fft.ifft(gain_squared).real[kt % len(observed)]
    rhs = np.fft.ifft(np.sum(filters.conj() * np.fft.fft(residual), axis=0))
    partial[locations] = np.linalg.solve(gram, rhs.real[locations])
    return partial


def rms(signal):
    return np.linalg.norm(signal) / np.sqrt(len(signal))


def envelope_marker(signal, fs, fault_frequency):
    freq = np.fft.fftfreq(len(signal), 1/fs)
    resonant_band = (freq >= 2000) & (freq <= 4000)
    envelope = np.abs(np.fft.ifft(2*np.fft.fft(signal) * resonant_band))
    marker_band = (freq >= fault_frequency-3) & (freq <= fault_frequency+3)
    return np.linalg.norm(np.fft.fft(envelope)[marker_band]) / len(signal)


def scenario(reference, filters, locations, label, fault_frequency):
    n = len(reference)
    amplitudes = 10 * rms(reference) * (-1.0)**np.arange(len(locations))
    observed = reference.copy()
    observed[locations] += amplitudes
    clean = np.ones(n, dtype=bool)
    clean[locations] = False
    tolerance = 0.001*rms(reference)
    mask = edit_mask(n, locations, amplitudes, tolerance)
    contaminated = analyze(observed, filters)
    truth = analyze(reference, filters)
    realized_leakage = np.max(np.abs(contaminated-truth)[~mask])
    assert realized_leakage <= tolerance * (1+1e-10)
    edited = np.stack([interpolate(c, bad) for c, bad in zip(contaminated, mask)])
    gain_squared = np.sum(np.abs(filters)**2, axis=0)
    reconstructed = synthesize(edited, filters, gain_squared).real
    consistency = np.linalg.norm(edited - analyze(reconstructed, filters))
    coefficient_error = np.linalg.norm(edited-truth)
    signal_bound = coefficient_error / np.sqrt(gain_squared.min())
    assert np.linalg.norm(reconstructed-reference) <= signal_bound*(1+1e-10)
    fixed = frozen_samples(observed, locations, edited, filters, gain_squared)
    assert np.array_equal(fixed[clean], reference[clean])
    residual = analyze(fixed, filters) - edited
    gradient = np.fft.ifft(np.sum(filters.conj() * np.fft.fft(residual), axis=0))
    np.testing.assert_allclose(gradient.real[locations], 0, rtol=0, atol=2e-11)
    repairs = {
        "injected": observed,
        "time-linear": interpolate(observed, ~clean),
        "wavelet-linear": reconstructed,
        "wavelet-frozen": fixed,
    }
    print(f"{label} tags={len(locations)} mask max={max(mask.sum(axis=1))} "
          f"leakage={realized_leakage:.3g} budget={tolerance:.3g} "
          f"relative inconsistency={consistency / np.linalg.norm(edited):.5f}")
    marker = envelope_marker(reference, 12000, fault_frequency) if fault_frequency else None
    marker_bias = {}
    for name, repair in repairs.items():
        error = repair-reference
        message = (f"  {name:14s} all-rms={rms(error):.6g} "
                   f"tag-rms={rms(error[locations]):.6g} clean-rms={rms(error[clean]):.6g}")
        if marker is not None:
            line = envelope_marker(repair, 12000, fault_frequency)
            marker_bias[name] = (line-marker)/marker
            message += f"  marker={line:.6g} rel.bias={marker_bias[name]:+.3%}"
        print(message)
    return marker_bias


def single_complex_edit(reference):
    raw = bank(len(reference), morlet=True)
    normalized = raw / np.sqrt(np.sum(np.abs(raw)**2, axis=0))
    data = analyze(reference, normalized)
    gain_squared = np.ones(len(reference))
    restored = synthesize(data, normalized, gain_squared)
    np.testing.assert_allclose(restored, reference, rtol=0, atol=3e-12)
    delta = 1e-5*(1+2j)
    modified = data.copy()
    modified[2, 317] += delta
    decoded = synthesize(modified, normalized, gain_squared)
    consistent = analyze(decoded, normalized)
    error = np.linalg.norm(decoded-reference)
    remainder = np.linalg.norm(modified-consistent)
    assert error <= abs(delta)*(1+1e-9)
    np.testing.assert_allclose(error**2 + remainder**2, abs(delta)**2, rtol=1e-8, atol=0)
    print(f"single complex edit={abs(delta):.6g} synthesis shift={error:.6g} "
          f"off-range residual={remainder:.6g}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record_directory", type=Path, help="directory with original 97.mat and 105.mat")
    source = parser.parse_args().record_directory
    for record, expected_hash in RECORDS.items():
        path = source / f"{record}.mat"
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected_hash:
            raise ValueError(f"unexpected source checksum for {path}")
        values = loadmat(path)
        label = f"X{record:03d}"
        reference = values[f"{label}_DE_time"].ravel()[8192:24576]
        filters = bank(len(reference))
        locations = np.arange(620, len(reference)-600, 747)
        is_fault = record == 105
        fault_frequency = 5.4152*float(values[f"{label}RPM"].item())/60 if is_fault else None
        scenario(reference, filters, locations, f"record {record} spaced", fault_frequency)
        if is_fault:
            peak_tags = np.array([
                k-90 + np.argmax(np.abs(reference[k-90:k+91])) for k in locations
            ])
            bias = scenario(reference, filters, peak_tags, "record 105 impact overlap", fault_frequency)
            assert abs(bias["wavelet-frozen"]) < 0.02 < abs(bias["time-linear"])
            single_complex_edit(reference)


if __name__ == "__main__":
    main()

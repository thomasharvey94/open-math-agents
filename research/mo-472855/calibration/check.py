"""Exact structural and seeded shot-noise checks for the 144-mask experiment."""

import numpy as np

from calibration import calibration_frame, conditional_moments, flat_masks, paley12, reconstruct


def main():
    rng = np.random.default_rng(472855)
    h = 12
    d = h * h
    hadamard = paley12()
    input_masks, output_masks = flat_masks(hadamard)
    frame = calibration_frame()
    assert np.array_equal(hadamard @ hadamard.T, h * np.eye(h, dtype=np.int64))
    assert np.array_equal(hadamard @ input_masks @ hadamard.T, h * output_masks)
    assert np.array_equal(frame @ frame.T, d * np.eye(d, dtype=np.int64))
    assert np.array_equal(frame.T @ frame, d * np.eye(d, dtype=np.int64))
    assert np.all(frame.sum(axis=0) == h) and np.all(frame.sum(axis=1) == h)
    assert np.count_nonzero(np.kron(hadamard, hadamard).sum(axis=1)) == 1

    # The simplex-constrained repair returns the exact profile for any single erasure.
    raw_profile = np.arange(1, d + 1, dtype=np.int64)
    flux = raw_profile.sum()
    profile = raw_profile / flux
    ideal = frame @ raw_profile
    plus, minus = flux + ideal, flux - ideal
    assert np.allclose(reconstruct(frame, plus.astype(np.uint16), minus.astype(np.uint16)),
                       profile, atol=2e-16, rtol=0)
    for missing in range(d):
        keep = np.arange(d) != missing
        recovered = reconstruct(frame, plus * keep, minus * keep, repair_single_loss=True)
        assert np.allclose(recovered, profile, atol=2e-16, rtol=0)
        assert np.array_equal(
            d * raw_profile,
            frame[keep].T @ ideal[keep] + frame[missing] *
            (h * flux - ideal[keep].sum()),
        )
    direction = frame[3] - frame[12]
    assert np.all(3 + direction > 0) and np.all(3 - direction > 0)
    assert direction.sum() == 0
    keep = ~np.isin(np.arange(d), [3, 12])
    assert np.array_equal(frame[keep] @ (3 + direction), frame[keep] @ (3 - direction))

    # In a photon budget with equal counts, the uniform profile has equal coefficient variances.
    totals = np.full(d, 1600)
    uniform = np.full(d, 1 / d)
    _, full_variance = conditional_moments(frame, uniform, totals)
    expected = (1 - 1 / d) / (d * totals[0])
    assert np.allclose(full_variance, expected, atol=1e-18, rtol=0)
    totals[37] = 0
    _, repaired_variance = conditional_moments(frame, uniform, totals, repair_single_loss=True)
    assert np.allclose(repaired_variance / full_variance, 2 * (1 - frame[37] / h))
    assert np.isclose(max(repaired_variance / full_variance), 13 / 6)

    # The independent Poisson pairs vary more than eightfold in expected detected totals.
    illumination = np.geomspace(0.3, 2.5, d)
    flux = 400
    samples = 20000
    mu = frame @ profile
    plus = rng.poisson(flux * illumination * (1 + mu) / 2, size=(samples, d))
    minus = rng.poisson(flux * illumination * (1 - mu) / 2, size=(samples, d))
    totals = plus + minus
    assert totals.min() > 0
    estimates = ((plus - minus) / totals) @ frame / d
    predicted_variance = np.mean(np.sum((1 - mu**2) / totals, axis=1) / d**2)
    empirical_mse = np.mean((estimates - profile)**2)
    assert abs(empirical_mse / predicted_variance - 1) < 0.02
    largest_mean_z = np.max(np.abs(estimates.mean(axis=0) - profile)) / (
        predicted_variance / samples)**0.5
    assert largest_mean_z < 5

    # Pixel-versus-rest pairs share the same average variance at equal photon counts.
    photons = 1600
    _, hadamard_variance = conditional_moments(frame, profile, np.full(d, photons))
    raster_variance = profile * (1 - profile) / photons
    assert np.isclose(hadamard_variance.mean(), raster_variance.mean())
    # Coherent within-pair imbalance is not removed by contrast normalization.
    mean, _ = conditional_moments(frame, profile, np.full(d, photons),
                                  imbalance=0.02 * frame[:, 0])
    assert abs((mean - profile)[0]) > 0.019
    print(f"144 masks; exact integer single-pair recovery checked for all {d} omissions")
    print(f"Worst equal-noise single-pair variance multiplier: {max(repaired_variance / full_variance):.6f}")
    print(f"Poisson experiment: empirical MSE {empirical_mse:.8g}, predicted {predicted_variance:.8g}")
    print(f"Largest empirical mean error in standard errors: {largest_mean_z:.3f}")
    print(f"Equal-count worst variance ratio, pixel-versus-rest / frame: "
          f"{raster_variance.max() / hadamard_variance.max():.4f}")
    print(f"2% coherent gain imbalance creates pixel-0 bias {(mean - profile)[0]:.6f}")


if __name__ == "__main__":
    main()

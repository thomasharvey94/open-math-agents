"""Bounded importance weights for a quadratic with coordinatewise absolute values."""

from dataclasses import dataclass
from math import exp, inf, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog


@dataclass(frozen=True)
class Tilt:
    factor: np.ndarray
    center: np.ndarray
    residual: np.ndarray

    @property
    def log_scale(self) -> float:
        center_image = self.factor @ self.center
        normalizer = len(self.residual) * log(2) - np.log1p(-self.residual**2).sum()
        return float(center_image @ center_image / 2 + normalizer)


@dataclass(frozen=True)
class Estimate:
    mean_weight: float
    radius: float
    log_scale: float

    @property
    def weight_interval(self) -> tuple[float, float]:
        return max(0.0, self.mean_weight - self.radius), min(1.0, self.mean_weight + self.radius)

    @property
    def log_interval(self) -> tuple[float, float]:
        lower, upper = self.weight_interval
        return tuple(self.log_scale + log(p) if p > 0 else -inf for p in (lower, upper))

    @property
    def relative_radius(self) -> float:
        lower, _ = self.weight_interval
        return self.radius / lower if lower > 0 else inf


def from_center(factor: np.ndarray, b: np.ndarray, center: np.ndarray) -> Tilt:
    """Prepare a supplied center for A = factor.T @ factor."""
    factor = np.asarray(factor, dtype=float)
    b = np.asarray(b, dtype=float)
    center = np.asarray(center, dtype=float)
    if factor.ndim != 2 or b.shape != (factor.shape[1],) or center.shape != b.shape:
        raise ValueError("incompatible factor, b, and center shapes")
    if not all(np.isfinite(arr).all() for arr in (factor, b, center)):
        raise ValueError("factor, b, and center must be finite")
    residual = b - factor.T @ (factor @ center)
    if np.any(np.abs(residual) >= 1):
        raise ValueError("the supplied center must give strict coordinate tilts inside (-1, 1)")
    return Tilt(factor, center, residual)


def choose_center(factor: np.ndarray, b: np.ndarray) -> Tilt:
    """Solve the sup-norm linear program over the range of the quadratic."""
    factor, b = np.asarray(factor, dtype=float), np.asarray(b, dtype=float)
    if factor.ndim != 2 or b.shape != (factor.shape[1],) or not len(b):
        raise ValueError("incompatible factor and b shapes")
    if not (np.isfinite(factor).all() and np.isfinite(b).all()):
        raise ValueError("factor and b must be finite")
    rank_end = factor.shape[0]
    objective = np.r_[np.zeros(rank_end), 1.0]
    minus_radius = -np.ones((len(b), 1))
    constraints = np.r_[np.c_[factor.T, minus_radius], np.c_[-factor.T, minus_radius]]
    result = linprog(objective, A_ub=constraints, b_ub=np.r_[b, -b],
                     bounds=[(None, None)] * rank_end + [(0.0, None)], method="highs")
    if not result.success:
        raise RuntimeError(f"the feasibility solver returned {result.message}")
    center = np.linalg.lstsq(factor, result.x[:-1], rcond=None)[0]
    return from_center(factor, b, center)


def evaluate(tilt: Tilt, draws: int, confidence: float, rng: np.random.Generator) -> Estimate:
    if draws <= 0 or not 0 < confidence < 1:
        raise ValueError("draws must be positive and confidence must lie in (0, 1)")
    plus = np.reciprocal(1 - tilt.residual)
    minus = np.reciprocal(1 + tilt.residual)
    center_image = tilt.factor @ tilt.center
    sum_weights = 0.0
    for start in range(0, draws, 4096):
        shape = (min(4096, draws - start), len(tilt.residual))
        x = rng.exponential(scale=plus, size=shape) - rng.exponential(scale=minus, size=shape)
        projected = x @ tilt.factor.T - center_image
        sum_weights += float(np.exp(-np.einsum("ij,ij->i", projected, projected) / 2).sum())
    radius = sqrt(log(2 / (1 - confidence)) / (2 * draws))
    return Estimate(sum_weights / draws, radius, tilt.log_scale)


def rank_one_reference(tilt: Tilt) -> tuple[float, float]:
    """Independently integrate the product characteristic function against a Gaussian."""
    if tilt.factor.shape[0] != 1:
        raise ValueError("the reference integrator requires one row in the factor")
    row = tilt.factor[0]
    shift = row @ tilt.center
    s = tilt.residual
    denominator_at_zero = 1 - s**2

    def integrand(t: float) -> float:
        factors = denominator_at_zero / (1 - (s + 1j * t * row)**2)
        return sqrt(2 / pi) * exp(-t*t/2) * float((np.exp(-1j * t * shift) * np.prod(factors)).real)

    return quad(integrand, 0, np.inf, epsabs=5e-14, epsrel=5e-13)


def singular_example(dimension: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    if dimension <= 0 or dimension % 2:
        raise ValueError("choose a positive, even dimension for the paired example")
    factor = np.full((1, dimension), 1 / sqrt(dimension))
    center = 2.5 * factor[0]
    b = factor.T @ (factor @ center) + np.tile([0.85, -0.85], dimension // 2)
    return factor, b, center


def main() -> None:
    from time import perf_counter

    for n in (80, 120, 150):
        factor, b, _ = singular_example(n)
        tilt = choose_center(factor, b)
        start = perf_counter()
        estimate = evaluate(tilt, 80_000, 0.95, np.random.default_rng(134019 + n))
        elapsed = perf_counter() - start
        reference, _ = rank_one_reference(tilt)
        low, high = estimate.weight_interval
        print(f"n={n:3}, rank=1, max|b|={np.max(np.abs(b)):.4f}, max|s|={np.max(np.abs(tilt.residual)):.4f}, "
              f"p={estimate.mean_weight:.7f}, 95% interval [{low:.7f}, {high:.7f}], "
              f"reference={reference:.7f}, rel bound={estimate.relative_radius:.2%}, "
              f"log(I)={tilt.log_scale + log(reference):.6f}, {elapsed:.3f}s")


if __name__ == "__main__":
    main()

"""Exact position-filter and independent joint Gaussian conditioning replay."""
from fractions import Fraction as F
from math import erf, sqrt


ACCEL_VAR = F(1, 100)  # Independent acceleration held constant for one second.
MEAS_VAR = F(1)
HORIZON = 24


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def acceleration(t):
    return F((t // 4) % 3 - 1, 5)


def reading(t):
    return F(10) + F(2 * t, 5) + F((7 * t) % 9 - 4, 10)


def predict(mean, cov, t):
    x, v = mean
    xx, xv, vv = cov
    u = acceleration(t)
    return ((x + v + u / 2, v + u),
            (xx + 2 * xv + vv + ACCEL_VAR / 4,
             xv + vv + ACCEL_VAR / 2, vv + ACCEL_VAR))


def update(mean, cov, observation):
    x, v = mean
    xx, xv, vv = cov
    residual = observation - x
    s = xx + MEAS_VAR
    return ((x + xx / s * residual, v + xv / s * residual),
            (xx - xx * xx / s, xv - xx * xv / s, vv - xv * xv / s))


def delayed_position_variance(cov, delay):
    xx, xv, vv = cov
    return (xx + 2 * delay * xv + delay**2 * vv
            + ACCEL_VAR * F(delay * (4 * delay**2 - 1), 12))


def latent_state(t, dimension):
    # Independent, unit-variance latent normals for the prior, acceleration and
    # measurement noise. The position formula is the discrete impulse response.
    x, v = [F(0)] * dimension, [F(0)] * dimension
    x[0], x[1], v[1] = 2, F(t, 2), F(1, 2)
    mean_x, mean_v = F(10) + F(t, 2), F(1, 2)
    for k in range(t):
        weight = F(2 * (t - k) - 1, 2)
        x[2 + k], v[2 + k] = weight / 10, F(1, 10)
        mean_x += weight * acceleration(k)
        mean_v += acceleration(k)
    return (mean_x, mean_v), (x, v)


def joint_observation_basis(t):
    dimension = 2 + t + (t + 1)
    basis = []
    for k in range(t + 1):
        means, rows = latent_state(k, dimension)
        direction = rows[0]
        direction[2 + t + k] = F(1)
        residual = reading(k) - means[0]
        for previous, value, variance in basis:
            coefficient = dot(direction, previous) / variance
            direction = [a - coefficient * b for a, b in zip(direction, previous)]
            residual -= coefficient * value
        basis.append((direction, residual, dot(direction, direction)))
    return basis


def condition_target(means, rows, observed):
    # Condition the joint multivariate Gaussian directly by orthogonal projection.
    means = list(means)
    rows = [row.copy() for row in rows]
    for direction, value, variance in observed:
        for j, row in enumerate(rows):
            coefficient = dot(row, direction) / variance
            means[j] += coefficient * value
            rows[j] = [a - coefficient * b for a, b in zip(row, direction)]
    x, v = rows
    return tuple(means), (dot(x, x), dot(x, v), dot(v, v))


def verify(t=HORIZON):
    filtered = []
    mean, cov = (F(10), F(1, 2)), (F(4), F(0), F(1, 4))
    for k in range(t + 1):
        mean, cov = update(mean, cov, reading(k))
        filtered.append((mean, cov))
        mean, cov = predict(mean, cov, k)
    basis = joint_observation_basis(t)
    target = latent_state(t, 2 + t + t + 1)
    table = []
    for delay in range(t + 1):
        k = t - delay
        mean, cov = filtered[k]
        formula = delayed_position_variance(cov, delay)
        for step in range(k, t):
            mean, cov = predict(mean, cov, step)
        assert cov[0] == formula
        assert (mean, cov) == condition_target(*target, basis[:k + 1])
        table.append((delay, mean[0], cov[0]))
    # Nested observation sets at a *fixed target time* imply an increasing
    # uncertainty as the observed prefix becomes shorter.
    assert all(a[2] <= b[2] for a, b in zip(table, table[1:]))
    return table


if __name__ == "__main__":
    results = verify()
    for delay, mean_x, variance in results:
        print(f"{delay:2} s  position {float(mean_x):7.3f} m"
              f"  two-sigma half-width {2 * sqrt(float(variance)):7.3f} m")
    print("Largest delay meeting a +/-2 m two-sigma budget:",
          max(d for d, _, variance in results if variance <= 1), "s")
    print(f"Model coverage of a two-sigma interval: {erf(sqrt(2)):.8%}")

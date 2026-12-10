"""Solve the hinge-forced heat benchmark and audit residuals in exact arithmetic."""

from fractions import Fraction as F
from itertools import product

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


BETA = F(3, 5)
MIXED_SCALE = F(4, 5)
DIRECTIONS = ((1, 0, 1 - BETA), (0, 1, 1 - BETA), (1, 1, BETA))
NEIGHBORS = tuple(
    (sign * di, sign * dj, w)
    for di, dj, w in DIRECTIONS
    for sign in (-1, 1)
)
DIAGONAL = 2 * sum(weight for _, _, weight in DIRECTIONS)


def ordinary_part(t, s):
    q = (s - BETA * t) / MIXED_SCALE
    return (t**4 - 6 * t**2 * q**2 + q**4) / 10 + 2 * t + s


def hinge_lift(t):
    p = max(t, F(0))
    return -p**3 / 6 + p**4 / 48


def normalized_lift_laplacian(t):
    p = max(t, F(0))
    return -p + p**2 / 4


def exact_flux(s):
    """-u_x-beta*u_y at the interface. Here b/a=beta and a=1 at x=1."""
    qt = -BETA / MIXED_SCALE
    qs = 1 / MIXED_SCALE
    q = s / MIXED_SCALE
    ux = F(2) + 4 * q**3 * qt / 10
    uy = F(1) + 4 * q**3 * qs / 10
    return -ux - BETA * uy


def row(grid, i, j):
    return sum(w * grid[i + di][j + dj] for di, dj, w in NEIGHBORS) - DIAGONAL * grid[i][j]


def solve(n, g, rhs):
    """Solve -M_h u=rhs for interior nodes with the given Dirichlet data."""
    cols, rows, entries = [], [], []
    right = np.zeros((n - 1) ** 2)
    position = {(i, j): k for k, (i, j) in enumerate(product(range(1, n), repeat=2))}
    for (i, j), k in position.items():
        right[k] = float(rhs[i][j])
        rows.append(k)
        cols.append(k)
        entries.append(float(DIAGONAL))
        for di, dj, w in NEIGHBORS:
            neighbor = (i + di, j + dj)
            if neighbor in position:
                rows.append(k)
                cols.append(position[neighbor])
                entries.append(-float(w))
            else:
                right[k] += float(w * g[neighbor[0]][neighbor[1]])
    matrix = coo_matrix((entries, (rows, cols)), shape=(len(position), len(position))).tocsr()
    interior = spsolve(matrix, right)
    result = [list(line) for line in g]
    for (i, j), k in position.items():
        # Every exact verifier operation sees the precise binary64 output,
        # independent of solver convergence claims or platform rounding.
        result[i][j] = F(float(interior[k]))
    return result


def flux_formula(grid, n, j, h):
    left = (n - 1) // 2
    right = n - left
    denominator = (right - left) * h
    dx = (grid[right][j] - grid[left][j]) / denominator
    if n % 2 == 0:
        mid = n // 2
        dy = (grid[mid][j + 1] - grid[mid][j - 1]) / (2 * h)
    else:
        dy = (
            grid[left][j + 1] - grid[left][j - 1]
            + grid[right][j + 1] - grid[right][j - 1]
        ) / (4 * h)
    return -(dx + BETA * dy)


def benchmark(n):
    h = F(2, n)
    ts = [i * h - 1 for i in range(n + 1)]
    v = [[ordinary_part(t, s) for s in ts] for t in ts]
    q = [[hinge_lift(t)] * (n + 1) for t in ts]
    u = [[v[i][j] + q[i][j] for j in range(n + 1)] for i in range(n + 1)]
    # Divide L by a so that its second-order part is constant on the grid.
    f = [[max(t, F(0)) * (1 - t / 4) * h**2] * (n + 1) for t in ts]
    corrected_rhs = [
        [
            f[i][j] + normalized_lift_laplacian(ts[i]) * h**2
            for j in range(n + 1)
        ]
        for i in range(n + 1)
    ]
    vhat = solve(n, v, corrected_rhs)
    raw = solve(n, u, f)
    peak = lambda fun: max(abs(fun(i, j)) for i, j in product(range(1, n), repeat=2))
    residual = peak(lambda i, j: (row(vhat, i, j) + corrected_rhs[i][j]) / h**2)
    consistency = peak(lambda i, j: (row(v, i, j) + corrected_rhs[i][j]) / h**2)
    raw_consistency = peak(lambda i, j: (row(u, i, j) + f[i][j]) / h**2)
    # The same exact consistency constant follows directly from the
    # centered stencil acting on the homogeneous quartic part of v.
    coeff = sum(w * (ordinary_part(F(di), F(dj)) +
                     ordinary_part(F(-di), F(-dj))) for di, dj, w in DIRECTIONS)
    assert consistency == abs(coeff) * h**2, (consistency, coeff, abs(coeff) * h**2)
    # The three direction pairs are positive. For B=(1-t²)/2,
    # -M_h B=1 at every interior point, and the boundary error is zero.
    error_bound = (residual + consistency) / 2
    value_error = peak(lambda i, j: vhat[i][j] - v[i][j])
    raw_error = peak(lambda i, j: raw[i][j] - u[i][j])
    assert value_error <= error_bound
    assert consistency <= F(1, 10) * h**2
    flux_error = max(abs(flux_formula(vhat, n, j, h) - exact_flux(ts[j]))
                     for j in range(1, n))
    flux_error_raw = max(abs(flux_formula(raw, n, j, h) - exact_flux(ts[j]))
                         for j in range(1, n))
    flux_consistency = max(abs(flux_formula(v, n, j, h) - exact_flux(ts[j]))
                           for j in range(1, n))
    flux_bound = (F(1 if n % 2 == 0 else 2) + BETA) * error_bound / h + flux_consistency
    assert flux_error <= flux_bound
    return (n, consistency, raw_consistency, value_error, raw_error, error_bound,
            flux_error, flux_error_raw, flux_bound, residual)


def main():
    print(" n  corr LTE   raw LTE    corr value   raw value    value bound  "
          "corr flux    raw flux     flux bound   solve residual")
    for n in (12, 13, 24, 25, 48, 49, 96, 97):
        result = benchmark(n)
        print(f"{n:2}  " + "  ".join(f"{float(value):.3e}" for value in result[1:]))


if __name__ == "__main__":
    main()

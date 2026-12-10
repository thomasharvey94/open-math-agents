"""Finite-record correlation designs for a stationary separable Gaussian AR(1)."""
import numpy as np


def project_off(values, design):
    # Retain all design columns, even when their rank is smaller than their count.
    # The full set of QR columns contains their span and removes a fixed dimension.
    q, _ = np.linalg.qr(design, mode="reduced")
    return values - q @ (q.T @ values)


def unit_columns(values):
    lengths = np.linalg.norm(values, axis=0)
    if np.any(lengths == 0):
        raise ValueError("a channel has zero residual variation")
    return values / lengths


def contrast_correlations(observations, neighbors, design):
    """Project independent conditional rows off observed conditional-mean features."""
    n = observations.shape[1]
    width = n if design == "common" else 2
    m = 372 + 1 + width * len(neighbors)
    y = observations[:m]
    if len(y) != m:
        raise ValueError(f"the {design} design needs {m} conditional rows")
    features = [f[:m] for f in neighbors]
    intercept = np.ones(m)
    if design == "common":
        z = unit_columns(project_off(y, np.column_stack([intercept, *features])))
        return z.T @ z
    out = np.eye(n)
    for i in range(n):
        for j in range(i):
            indices = [j, i]
            d = np.column_stack([intercept, *(f[:, indices] for f in features)])
            z = unit_columns(project_off(y[:, indices], d))
            out[i, j] = out[j, i] = z[:, 0] @ z[:, 1]
    return out


def correlation(frames, design="common", rho=None):
    """Return an estimate for up to 32 channels, using the first design window.

    'known' needs the true fixed rho, 'common' and 'pair' need no estimate.
    The pair design can return a matrix that is not positive semidefinite.
    """
    x = np.asarray(frames, dtype=float)
    if x.ndim != 2 or not 2 <= x.shape[1] <= 32:
        raise ValueError("provide rows of recordings for 2 to 32 channels")
    n = x.shape[1]
    if design == "known":
        if rho is None or not -1 < rho < 1:
            raise ValueError("the known design requires the true AR coefficient in (-1,1)")
        rows = 373
    elif design in ("common", "pair"):
        if rho is not None:
            raise ValueError("the unknown-coefficient designs take no fitted parameter")
        m = 372 + (n + 1 if design == "common" else 3)
        rows = 2*m + 1
    else:
        raise ValueError("choose known, common, or pair")
    if len(x) < rows or not np.isfinite(x[:rows]).all():
        raise ValueError(f"need {rows} consecutive finite recordings")
    x = x[:rows] - x[0]
    if design == "known":
        first = np.sqrt((1-rho)*(1+rho))
        y = np.vstack((first*x[:1], x[1:] - rho*x[:-1]))
        d = np.full((rows, 1), 1-rho)
        d[0, 0] = first
        z = unit_columns(project_off(y, d))
        return z.T @ z
    neighbors = x[:-2:2] + x[2::2]
    return contrast_correlations(x[1::2], [neighbors], design)


def grid_correlation(image, design="common"):
    """For a separable Gaussian field with the precision structure in grid.md."""
    x = np.asarray(image, dtype=float)
    if x.ndim != 3 or min(x.shape[:2]) < 3 or not 2 <= x.shape[2] <= 32:
        raise ValueError("provide a rectangular image with 2 to 32 channels")
    if design not in ("pair", "common") or not np.isfinite(x).all():
        raise ValueError("choose pair or common and supply finite pixel readings")
    x = x - x[0, 0]
    i,j = np.indices((x.shape[0]-2,x.shape[1]-2))
    keep = (i+j)%2 == 0
    i,j = i[keep]+1, j[keep]+1
    return contrast_correlations(x[i,j], [x[i,j-1]+x[i,j+1], x[i-1,j]+x[i+1,j]], design)

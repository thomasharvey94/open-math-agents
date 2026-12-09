"""Reproduce the common-signal calibration examples. Requires NumPy 1.24+."""

import numpy as np


def neighbors(n, offsets):
    return [[(i+j) % n for j in offsets] for i in range(n)]


def signals(n, samples, common, local, heterogeneous):
    # Distinct sampled real Fourier modes have exactly unit RMS and zero mean.
    time = np.arange(samples) + 0.5
    innovations = np.sqrt(2)*np.cos(2*np.pi*np.outer(time, np.arange(1, n+2))/samples)
    idx = np.arange(n)
    lag = np.abs(idx[:, None]-idx[None, :])
    # Periodic AR(1) covariance on the sensor ring, normalized on the diagonal.
    cov = (local**lag+local**(n-lag))/(1+local**n)
    loading = 1 + heterogeneous*(4*np.minimum(idx,n-idx)/n-1)
    return (np.sqrt(common)*innovations[:, :1]*loading +
            np.sqrt(1-common)*innovations[:, 1:] @ np.linalg.cholesky(cov).T)/np.sqrt(samples)


def local_regressions(design, sets):
    n = design.shape[1]
    pre = np.eye(n)
    variances = []
    for i, ids in enumerate(sets):
        predictors = design[:, ids]
        coeff = np.linalg.lstsq(predictors, design[:, i], rcond=None)[0]
        residual = design[:, i]-predictors @ coeff
        variances.append(float(residual @ residual))
        pre[i, ids] = -coeff
        pre[i] /= variances[-1]
    return pre, np.array(variances)


def two_level(gram, pre):
    n = len(gram)
    unit = np.ones((n, 1))
    coarse = unit @ unit.T / (unit.T @ gram @ unit).item()
    left = np.eye(n)-coarse @ gram
    return coarse + left @ pre @ left.T


def audit(name, gram, pre, rhs, reference, tol=1.e-8):
    n = len(rhs)
    error_map = np.eye(n)-pre @ gram
    radius = float(max(abs(np.linalg.eigvals(error_map))))
    power = next((p for p in (1, 2, 4, 8, 16, 32, 64)
                  if np.linalg.norm(np.linalg.matrix_power(error_map, p), np.inf) < 0.999999), None)
    x = np.zeros(n)
    steps = 'limit'
    for k in range(5001):
        remaining = rhs-gram @ x
        if np.linalg.norm(remaining) <= tol*np.linalg.norm(rhs):
            steps = str(k)
            break
        if np.linalg.norm(remaining) > 1.e7*np.linalg.norm(rhs):
            steps = 'diverged'
            break
        x += pre @ remaining
    relerr = np.linalg.norm(x-reference)/np.linalg.norm(reference)
    print(f'{name:24s} {radius:10.6f} {str(power or "-"):>5s} {steps:>10s} {relerr:12.3g}')
    return radius, steps


def cg(gram, rhs, tol=1.e-8):
    x = np.zeros(len(rhs))
    residual = rhs.copy()
    direction = residual.copy()
    for k in range(1, 4*len(rhs)+1):
        image = gram @ direction
        sq = residual @ residual
        alpha = sq/(direction @ image)
        x += alpha*direction
        residual -= alpha*image
        if np.linalg.norm(rhs-gram @ x) <= tol*np.linalg.norm(rhs):
            return x, k
        direction = residual+(residual @ residual)/sq*direction
    raise AssertionError('CG failed to meet the comparison tolerance')


def example(name, common, local, heterogeneous):
    n, samples = 48, 512
    sets = neighbors(n, (-2, -1, 1, 2))
    d = len(sets[0])
    design = signals(n, samples, common, local, heterogeneous)
    gram = design.T @ design
    pre, var = local_regressions(design, sets)
    unit = np.ones(n)
    idx = np.arange(n)
    # A reproducible broadband gain pattern exercises every spatial mode.
    truth = 0.8 + 0.4*np.sin(2*np.pi*idx/n) + 0.12*np.random.default_rng(426670).normal(size=n)
    signal = design @ truth
    # Use an independent QR/SVD normal-equation reference on the rectangular design.
    reference = np.linalg.lstsq(design, signal, rcond=None)[0]
    rhs = design.T @ signal
    corrected = two_level(gram, pre)
    jac = np.diag(1/np.diag(gram))
    jc = two_level(gram, jac)
    diagroot = np.diag(np.sqrt(np.diag(jac)))
    extremal = np.linalg.eigvalsh(diagroot @ gram @ diagroot)
    print(f'\n{name}; 48 channels, 4 neighbours, 512 time samples')
    print(f'local residual variances [{min(var):.6f},{max(var):.6f}], '
          f'condition number {np.linalg.cond(gram):.3f}')
    print('method                        radius block      steps    rel error')
    plain_rate, _ = audit('local regression', gram, pre, rhs, reference)
    corrected_rate, steps = audit('common + local', gram, corrected, rhs, reference)
    audit('common + diagonal', gram, jc, rhs, reference)
    # Also give the two-level diagonal baseline ideal spectral damping.
    chol = np.linalg.cholesky(jc)
    spectrum = np.linalg.eigvalsh(chol.T @ gram @ chol)
    audit('damped common + diag', gram, 2*jc/(spectrum[0]+spectrum[-1]), rhs, reference)
    audit('oracle damped Jacobi', gram, 2*jac/(extremal[0]+extremal[-1]), rhs, reference)
    x, count = cg(gram, rhs)
    print(f'unpreconditioned CG                               {count:4d} '
          f'{np.linalg.norm(x-reference)/np.linalg.norm(reference):12.3g}')
    assert steps.isdigit() and corrected_rate < 1
    if local == heterogeneous == 0:
        adj = np.zeros_like(gram)
        for i, ids in enumerate(sets):
            adj[i, ids] = 1
        c = common/(1+d*common)
        np.testing.assert_allclose(pre @ gram-np.eye(n), c*(np.ones_like(gram)-np.eye(n)-adj),
                                   rtol=2.e-12, atol=1.e-13)
        np.testing.assert_allclose(var, (1-common)*(1+d*common)/(1-common+d*common))
        fourier = [sum(np.cos(2*np.pi*k*np.array((-2,-1,1,2))/n)) for k in range(1,n)]
        np.testing.assert_allclose([plain_rate, corrected_rate],
                                   [c*(n-1-d), c*max(abs(1+np.array(fourier)))])
        np.testing.assert_allclose(jc @ gram, np.eye(n)*(1-common)+common*np.outer(unit,unit)/n,
                                   atol=2.e-13)


if __name__ == '__main__':
    example('Common reference plus independent channels', 0.65, 0., 0.)
    example('Nearby-channel crosstalk and unequal reference loading', 0.35, 0.72, 0.08)

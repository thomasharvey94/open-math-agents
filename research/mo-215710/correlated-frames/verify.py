from fractions import Fraction
from functools import partial
import numpy as np
from frames import correlation, grid_correlation


def bridge_cov(rho, t, u):
    return rho**abs(t-u)


def verify_bridge(rho, m):
    cov = partial(bridge_cov, rho)
    b = rho/(1+rho*rho)
    def residual_cov(t, u):
        return cov(t,u)-b*(cov(t-1,u)+cov(t+1,u))
    for t in range(1, 2*m, 2):
        for u in range(0, 2*m+1):
            expected = (1-rho*rho)/(1+rho*rho) if t==u else 0
            assert residual_cov(t,u) == expected


def verify_grid():
    from sympy import Matrix, Rational, eye
    side = 5
    precision = 4*eye(side**2)
    for i in range(side):
        for j in range(side):
            u = side*i+j
            if j+1 < side:
                precision[u,u+1] = precision[u+1,u] = Rational(-1,2)
            if i+1 < side:
                precision[u,u+side] = precision[u+side,u] = Rational(1,3)
    sites = [i*side+j for i in range(1,side-1) for j in range(1,side-1) if (i+j)%2==0]
    others = [i for i in range(side**2) if i not in sites]
    cov = precision.inv()
    conditional = cov[sites,sites]-cov[sites,others]*cov[others,others].inv()*cov[others,sites]
    assert conditional == eye(len(sites))/4
    assert (precision[sites,:]*cov[:,others]) == Matrix.zeros(len(sites),len(others))


if __name__ == "__main__":
    for r in (-99, -40, 0, 23, 90, 99):
        verify_bridge(Fraction(r, 100), 12)
    rng = np.random.default_rng(3621)
    n, rows = 6, 811
    x = rng.standard_normal((rows, n))
    rho = 0.94
    for k in range(1, rows):
        x[k] = rho*x[k-1] + np.sqrt(1-rho**2)*x[k]
    for name in ("known", "pair", "common"):
        arg = {"rho":rho} if name == "known" else {}
        est = correlation(x, name, **arg)
        shifted = correlation(x*np.arange(1,n+1) + np.arange(n), name, **arg)
        assert np.allclose(shifted, est, atol=1e-12)
        assert np.allclose(est.diagonal(), 1)
        if name != "pair":
            assert np.linalg.eigvalsh(est)[0] > -1e-12
    verify_grid()
    image = rng.standard_normal((32,32,32))
    for mode,size in (("pair",30),("common",32)):
        matrix = grid_correlation(image[:size,:size], mode)
        assert matrix.shape == (32,32) and np.allclose(matrix,matrix.T)
        assert np.allclose(matrix.diagonal(),1)
        if mode == "common":
            assert np.linalg.eigvalsh(matrix)[0] > -1e-12
    print("Exact spatial conditional covariance and both 32-channel image estimators passed.")
    print("Exact rational Gaussian bridge covariance checks passed for six coefficients.")
    print("All three estimators passed shift and positive-scale invariance checks.")

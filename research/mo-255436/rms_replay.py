"""Compare the clipping RMS expression with direct normal-density quadrature."""

import mpmath as mp


def density(x):
    return mp.exp(-x**2 / 2) / mp.sqrt(2 * mp.pi)


def rms_squared(sigma, limit):
    if sigma == 0:
        return mp.mpf(0)
    a = limit / sigma
    upper_tail = mp.erfc(a / mp.sqrt(2)) / 2
    return 2 * ((sigma**2 + limit**2) * upper_tail - sigma * limit * density(a))


def rms_squared_quadrature(sigma, limit):
    if sigma == 0:
        return mp.mpf(0)
    a = limit / sigma
    return 2 * mp.quad(
        lambda excess: (sigma * excess)**2 * density(a + excess),
        [0, mp.mpf("0.25"), 1, 3, 8, mp.inf],
    )


if __name__ == "__main__":
    mp.mp.dps = 70
    for inputs in [(0, 1), (1, 0), (1, 1), (1, 4), (1, 10), (2, 3), (".001", ".008")]:
        sigma, limit = map(mp.mpf, inputs)
        formula = rms_squared(sigma, limit)
        direct = rms_squared_quadrature(sigma, limit)
        assert mp.almosteq(formula, direct, rel_eps=mp.mpf("1e-43"), abs_eps=mp.mpf("1e-90"))
        print(f"sigma={sigma}, clip={limit}, RMS={mp.nstr(mp.sqrt(formula), 15)}")

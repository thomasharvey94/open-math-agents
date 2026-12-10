"""Independent floating-point Airy eigenfunction check. Requires NumPy and SciPy."""
import numpy as np
from scipy.integrate import quad
from scipy.special import ai_zeros, airy


def ratio(kappa, terms):
    y = 0.15
    # H=-kappa*d^2/dy^2+y/kappa after conjugation for c''=2.
    rho = kappa**(-2/3)
    zeros, _, _, slopes = ai_zeros(terms)
    exponents = np.exp(kappa*rho**2*zeros)
    target = airy(rho*y+zeros)[0] / slopes
    def pulse(z):
        return ((z-0.1)*(0.2-z))**3
    def integrands(z):
        initial = airy(rho*z+zeros)[0] / slopes
        airy_kernel = rho*np.dot(exponents, target*initial)
        moving = np.exp((z+y-1/6)/(2*kappa))*airy_kernel
        flat = (np.exp(-(z-y)**2/(4*kappa)) *
                -np.expm1(-z*y/kappa)/np.sqrt(4*np.pi*kappa))
        return moving*pulse(z),flat*pulse(z)
    vals = [quad(lambda z:integrands(z)[i],.1,.2,epsabs=1e-25)[0] for i in (0,1)]
    return vals


if __name__ == '__main__':
    results={}
    for k in (100,400):
        short=np.array(ratio(k,600))
        long=np.array(ratio(k,900))
        assert np.allclose(short,long,atol=0,rtol=1e-8)
        results[k]=long
        print(f'kappa={k}: curved / stationary = {long[0]/long[1]:.9f}')
    print(f'curved u100 / u400 = {results[100][0]/results[400][0]:.9f}')

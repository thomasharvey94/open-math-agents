"""Certified brackets for finite-box roots, independently checked by mesh refinement."""
from fractions import Fraction
from math import pi
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
import mpmath as mp
import numpy as np

from scattering import analytic_phase, as_interval, iv, shoot


def measured_side(k, length, index):
    # delta_infinity <= delta_L <= delta_infinity + (coth(L)-1)/k.
    frequency = as_interval(Fraction(k))
    d = shoot(k,stop="8",max_step=".025").phase_at_infinity
    e = iv.exp(-2*length)
    bound = 2*e/((1-e)*frequency)
    offset = frequency*length-index*iv.pi
    return iv.mpf([(d+offset).a,(d+offset+bound).b])


def bracket(length,index):
    approximate = brentq(lambda k:k*length+float(analytic_phase(str(k)))-index*pi,
                         index*pi/length,(index+1)*pi/length)
    # Analytic phase only chooses trial endpoints; all sign decisions use enclosures.
    span = 1e-5
    for _ in range(12):
        lower,upper = (format(approximate+s*span,".9f") for s in (-1,1))
        if measured_side(lower,length,index).b<0 and measured_side(upper,length,index).a>0:
            return lower,upper
        span *= 2
    raise ValueError("unable to separate endpoints")


def mesh(length,panels,count):
    h = length/panels
    sites = np.arange(1,panels)*h
    diagonal = 2/h**2+1/np.sinh(sites)**2
    values = eigh_tridiagonal(diagonal,np.full(len(sites)-1,-1/h**2),
                              select="i",select_range=(0,count-1),eigvals_only=True)
    return np.sqrt(values)


if __name__=="__main__":
    for length in (10,20,40):
        coarse = mesh(length,2000,3)
        fine = mesh(length,8000,3)
        for index in (1,2,3):
            lo,hi = bracket(length,index)
            if not float(lo)<fine[index-1]<float(hi):
                raise ArithmeticError("refined-mesh discrepancy")
            print(f"L={length}, j={index}: k in [{lo}, {hi}]; independent meshes "
                  f"{coarse[index-1]:.8f}, {fine[index-1]:.8f}",flush=True)

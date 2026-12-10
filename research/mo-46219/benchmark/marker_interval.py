"""Deterministic bounds on a diagnostic marker for interval-valued missing samples."""
from dataclasses import dataclass
import numpy as np


@dataclass
class MarkerBound:
    nominal: float
    gradient: np.ndarray
    magnitude: np.ndarray
    radius_profile: np.ndarray
    tangent_weights: np.ndarray
    norm_square: float
    linear_absolute: float

    def relative_bound(self, scale):
        """Bound error relative to the unknown true marker, in real arithmetic."""
        if scale < 0:
            raise ValueError("scale must be nonnegative")
        b = scale*self.radius_profile
        remainder = b.copy()
        nonzero = self.magnitude > 0
        small = nonzero & (b <= 2*self.magnitude)
        large = nonzero & ~small
        remainder[small] = .5*b[small]**2/self.magnitude[small]
        remainder[large] = 2*(b[large]-self.magnitude[large])
        w = self.tangent_weights
        lo = scale*self.linear_absolute + max(0.,-np.minimum(w,0)@remainder)
        hi = (scale*self.linear_absolute + max(0.,np.maximum(w,0)@remainder)
              + scale**2*self.norm_square/(2*self.nominal))
        if lo >= self.nominal:
            return np.inf
        return max(lo/(self.nominal-lo), hi/(self.nominal+hi))

    def admissible(self, target=.02):
        if not 0 < target < 1:
            raise ValueError("target must be between zero and one")
        low,high = 0.,1.
        while self.relative_bound(high) <= target:
            low,high = high,2*high
            if not np.isfinite(high):
                raise ValueError("unbounded radius")
        for _ in range(44):
            mid = (low+high)/2
            if self.relative_bound(mid)<=target:
                low = mid
            else:
                high = mid
        return low


def bands(n,fs,marker_frequency):
    freq = np.fft.fftfreq(n,1/fs)
    analytic = 2*((freq>=2000)&(freq<=4000))
    selected = np.flatnonzero((freq>0)&(abs(freq-marker_frequency)<=3))
    if not len(selected) or not np.any(analytic) or 4000 >= fs/2:
        raise ValueError("bands must lie inside the positive half-spectrum")
    return analytic,selected


def build(nominal, positions, radii, fs, marker_frequency):
    n = len(nominal)
    positions = np.asarray(positions,dtype=int)
    radii = np.asarray(radii,dtype=float)
    if (len(set(positions))!=len(positions) or not len(positions) or positions.min()<0 or
            positions.max()>=n or radii.shape!=positions.shape or not np.all(radii>0)):
        raise ValueError("need distinct in-range positions with positive radii")
    analytic,selected = bands(n,fs,marker_frequency)
    a = np.fft.ifft(analytic*np.fft.fft(nominal))
    amplitude = abs(a)
    f = np.fft.fft(amplitude)[selected]/n
    m = np.linalg.norm(f)
    if not m>0:
        raise ValueError("relative error requires a nonzero nominal marker")
    normalized = np.zeros(n,dtype=complex)
    normalized[selected] = f/m
    w = np.fft.ifft(normalized).real
    unit = np.divide(a,amplitude,out=np.zeros_like(a),where=amplitude>0)
    gradient = np.fft.ifft(analytic*np.fft.fft(w*unit)).real[positions]
    radius_vector = np.zeros(n)
    radius_vector[positions] = radii
    kernel = np.fft.ifft(analytic)
    profile = np.maximum(0,np.fft.ifft(np.fft.fft(abs(kernel))*np.fft.fft(radius_vector)).real)
    # Restrict the analytic-band Gram matrix to real perturbations on the mask.
    gram_lag = np.fft.ifft(analytic**2).real
    offset = (positions[:,None]-positions[None,:])%n
    gain_square = min(2.,np.abs(gram_lag[offset]).sum(1).max())
    return MarkerBound(m,gradient,amplitude,profile,w,
                       gain_square*np.dot(radii,radii)/(2*n),
                       np.dot(abs(gradient),radii))

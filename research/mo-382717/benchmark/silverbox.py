"""Fit a Duffing model on Silverbox training multisines; simulate complete held-out records."""
import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from scipy.io import loadmat
from scipy.signal import resample_poly


SAMPLE_HZ = 610.35
SCALE_V = .05
ARCHIVE_SHA256 = "2398dda503ac4c30f46c7a1ba09d8a8864d001cc71bbeb59f207a054cc592d8c"


def data(archive):
    if sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("expected the authors' SilverboxFiles.zip")
    with ZipFile(archive) as z:
        values = loadmat(BytesIO(z.read("SilverboxFiles/SNLS80mV.mat")))
    return values["V1"].ravel(), values["V2"].ravel()


def coefficients(u, y, nonlinear=True):
    # The first seven complete periodic stretches lie entirely within training.
    blocks = [slice(i, i+8192) for i in (40986,49678,58370,67062,75754,84446,93138)]
    assert all(40650 <= b.start and b.stop <= 105712 for b in blocks)
    ubias = np.mean([np.mean(u[b]) for b in blocks])
    ybias = np.mean([np.mean(y[b]) for b in blocks])
    omega = 2*np.pi*np.fft.rfftfreq(8192)
    use = (omega > 0) & (omega < 2*np.pi*130/SAMPLE_HZ)
    omega = omega[use]
    inputs, targets = [], []
    for b in blocks:
        x = (y[b]-ybias)/SCALE_V
        X = np.fft.rfft(x)[use]
        U = np.fft.rfft((u[b]-ubias)/SCALE_V)[use]
        cols = [1j*omega*X, X, -U]
        if nonlinear:
            cols.append(np.fft.rfft(x**3)[use])
        inputs.append(np.column_stack(cols))
        targets.append(omega**2*X)
    matrix = np.vstack(inputs)
    rhs = np.concatenate(targets)
    fit = np.linalg.lstsq(np.vstack([matrix.real,matrix.imag]),np.r_[rhs.real,rhs.imag],rcond=None)[0]
    damping, stiffness, gain = map(float,fit[:3])
    cubic = float(fit[3]) if nonlinear else 0.
    if min(damping,stiffness,gain) <= 0 or cubic < 0:
        raise ArithmeticError("fitted model is outside the hardening, damped regime")
    return (damping,stiffness,gain,cubic), ubias, ybias


def simulate(u, y, model, substeps=4, smoothing=False):
    (damping,stiffness,gain,cubic), ubias, ybias = model
    u = (u-ubias)/SCALE_V
    refined = (resample_poly(u,substeps*2,1,window=("kaiser",8.6),padtype="line").tolist()
               if smoothing else None)
    u = u.tolist()
    x = (y[0]-ybias)/SCALE_V
    v = (y[1]-y[0])/SCALE_V
    dt = 1/substeps
    def acceleration(x,v,force):
        return gain*force-damping*v-stiffness*x-cubic*x*x*x
    result = [x*SCALE_V+ybias]
    for index in range(len(u)-1):
        base = u[index]
        change = (u[index+1]-base)/substeps
        for j in range(substeps):
            if refined is None:
                start,mid,end = base,base+.5*change,base+change
            else:
                pos = 2*(index*substeps+j)
                start,mid,end = refined[pos:pos+3]
            a = acceleration(x,v,start)
            v2 = v+.5*dt*a
            b = acceleration(x+.5*dt*v,v2,mid)
            v3 = v+.5*dt*b
            c = acceleration(x+.5*dt*v2,v3,mid)
            v4 = v+dt*c
            d = acceleration(x+dt*v3,v4,end)
            x += (dt/6)*(v+2*v2+2*v3+v4)
            v += (dt/6)*(a+2*b+2*c+d)
            base += change
        result.append(x*SCALE_V+ybias)
    return np.asarray(result)


def evaluate(archive):
    u,y = data(archive)
    for nonlinear in (False,True):
        model = coefficients(u,y,nonlinear)
        print("model d,k,g,b and voltage offsets", model)
        for name, sl in [("multisine",slice(105712,127400)),("arrow",slice(100,40575))]:
            us,ys = u[sl], y[sl]
            pred = simulate(us,ys,model)
            refined = simulate(us,ys,model,substeps=8)
            filtered = simulate(us,ys,model,smoothing=True)
            for label, stop in [(name,len(us))]+([("arrow-within-range",32000)] if name=="arrow" else []):
                valid = slice(50,stop)
                error = 1000*(pred[valid]-ys[valid])
                resolution = 1000*np.max(abs(refined[valid]-pred[valid]))
                smooth_rmse = 1000*np.mean((filtered[valid]-ys[valid])**2)**.5
                print(f"{label}: {len(error)} samples, RMSE {np.mean(error**2)**.5:.4f} mV, "
                      f"max {np.max(abs(error)):.4f} mV, max step refinement {resolution:.6f} mV, "
                      f"band-limited input RMSE {smooth_rmse:.4f} mV")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    evaluate(parser.parse_args().archive)

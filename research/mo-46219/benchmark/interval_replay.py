"""Outward-rounded marker qualification for 108 finite CWRU waveforms."""
import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.io import loadmat
from threadpoolctl import threadpool_limits
from flint import acb,arb,ctx

sys.path.insert(0,str(Path(__file__).resolve().parent))
from gaps import fit,fit_statistics,inputs,sources_for


def transform(v,inverse=False):
    return acb.dft(v,inverse=inverse)


@lru_cache(maxsize=1)
def operator(n):
    band = [2 if 2000*n<=12000*k<=4000*n else 0 for k in range(n)]
    kernel = transform(band,True)
    abs_kernel_fft = transform([abs(x) for x in kernel])
    gram = [v.real for v in transform([v*v for v in band],True)]
    return band,abs_kernel_fft,gram


def audited(x,positions,rpm,scale,observed):
    n = len(x)
    band,hfft,gram = operator(n)
    idx = [k for k in range(1,(n+1)//2)
           if abs(12000*k*600000-54152*rpm*n)<=3*600000*n]
    # flint sees the binary input samples exactly at this precision.
    x = [arb(float(v)) for v in x]
    assert all(v.is_exact() for v in x)
    rms = (sum(v*v for v in x)/n).sqrt()
    radius = scale*rms
    spectrum = transform(x)
    analytic = transform([v*b for v,b in zip(spectrum,band)],True)
    amplitude = [abs(v) for v in analytic]
    f = transform(amplitude)
    m = sum(abs(f[i]/n)**2 for i in idx).sqrt()
    assert m>0 and all(a>0 for a in amplitude)
    fhat = [acb(0)]*n
    for i in idx:
        fhat[i] = f[i]/(n*m)
    w = [v.real for v in transform(fhat,True)]
    tangent = transform([c*v/a for c,v,a in zip(w,analytic,amplitude)])
    gradient = transform([v*b for v,b in zip(tangent,band)],True)
    mask = [int(i in positions) for i in range(n)]
    mask_fft = transform(mask)
    propagation = transform([v*h for v,h in zip(mask_fft,hfft)],True)
    linear = radius*sum(abs(gradient[j].real) for j in positions)
    lower_loss,upper_gain = linear,linear
    zero = arb(0)
    for p,c,a in zip(propagation,w,amplitude):
        b = radius*p.real
        # The first bound is globally valid. The improved far branch only
        # enters when the ball comparison proves its condition.
        rho = 2*(b-a) if b>=2*a else b*b/(2*a)
        lower_loss += (-c).max(zero)*rho
        upper_gain += c.max(zero)*rho
    # The maximum is enclosed even if some pairwise row comparisons overlap.
    max_row = zero
    for j in positions:
        max_row = max_row.max(sum(abs(gram[(j-k)%n]) for k in positions))
    gain = max_row.min(arb(2))
    upper_gain += gain*len(positions)*radius*radius/(4*n*m)
    assert lower_loss<m
    worst = (lower_loss/(m-lower_loss)).max(upper_gain/(m+upper_gain))
    assert worst < arb(1)/50, (rpm,len(positions),worst)
    # Check retrospectively whether the held-out original belongs to the box.
    residuals = [abs(arb(float(observed[j]))-x[j]) for j in positions]
    inside = all(v<=radius for v in residuals)
    if not inside:
        assert any(v>radius for v in residuals)
    return worst,inside


def main(cache):
    data,rpms = {},{}
    for r in json.loads(Path(__file__).with_name('cross-record-sources.json').read_text()):
        name = r['record']
        path = cache/(name+'.mat')
        assert hashlib.sha256(path.read_bytes()).hexdigest()==r['sha256']
        mat = loadmat(path)
        def col(s):
            return next(v.ravel() for k,v in mat.items() if k.endswith(s))
        data[name] = [col(k) for k in ('_DE_time','_FE_time','_BA_time')]
        rpms[name] = int(col('RPM').item())
    for length,numerator,denominator in ((1,119,100),(4,43,100),(8,9,40)):
        scale = arb(numerator)/denominator
        stats = {k:fit_statistics(v,length) for k,v in data.items()}
        count,inside = 0,0
        largest = arb(0)
        for name,channels in data.items():
            sources = sources_for(name,data,'new-load-and-size')
            intercept,beta = fit([stats[k] for k in sources],16+2*(length+16))
            for start in (65536,81920,98304):
                chunk = [x[start:start+16384] for x in channels]
                truth = chunk[0]
                peaks = [k-90+abs(truth[k-90:k+91]).argmax() for k in range(620,len(truth)-600,747)]
                begins = np.array(peaks)-length//2
                blocks = begins[:,None]+np.arange(length)
                repair = truth.copy()
                repair[blocks] = np.nan
                repair[blocks] = intercept+inputs([repair,*chunk[1:]],begins,length)@beta
                worst,fits = audited(repair,set(map(int,blocks.ravel())),rpms[name],scale,truth)
                largest = largest.max(worst)
                count += 1
                inside += int(fits)
        assert count==36
        print(f"gap {length}: {count} enclosures passed at radius {numerator}/{denominator} RMS; "
              f"{inside} originals inside; largest upper bound {largest}",flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache',type=Path)
    args = parser.parse_args()
    ctx.prec = 100
    with threadpool_limits(1):
        main(args.cache)

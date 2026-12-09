"""Bound continuous-band energy errors for a 16-sample motor vibration monitor."""
import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import numpy as np
from scipy.io import loadmat
from flint import arb, ctx


D=16
SCALE=10**19
RECORDS={105:"f80b0ea04fd06b372a0eaec7c056543ea37e4bb4727a5b173d2a5bacd2aa9cab",
         118:"b00628f8dd8d1d930af77fa465d1e5cdb385fe259489053f91f3680bda7f640e"}


def correlations(path,record):
    if sha256(path.read_bytes()).hexdigest()!=RECORDS[record]:
        raise ValueError("recording checksum mismatch")
    samples=loadmat(path)[f"X{record}_DE_time"].reshape(-1)
    values,idx=np.unique(samples,return_inverse=True)
    ratios=[v.as_integer_ratio() for v in values]
    denom=max(d for _,d in ratios)
    integers=np.array([n*(denom//d) for n,d in ratios],dtype=object)[idx]
    frames=integers[:len(integers)//D*D].reshape(-1,D)
    cov=np.empty((len(frames),D),dtype=object)
    cov[:,0]=(frames*frames).sum(axis=1)
    for k in range(1,D):
        cov[:,k]=2*(frames[:,:-k]*frames[:,k:]).sum(axis=1)
    if min(cov[:,0])<=0:
        raise ValueError("zero-energy frame")
    return cov,samples


def kernels(N):
    # The positive-frequency 750-Hz-wide band is centered at fs/4.
    with ctx.workprec(160):
        lo,hi=[],[]
        for k in range(D):
            if k==0:
                coeff=arb(1)/D
            elif k%2:
                coeff=arb(0)
            else:
                theta=arb.pi()*k
                denom=theta if N is None else N*(theta/N).sin()
                coeff=(-1)**(k//2)*(theta/D).sin()/denom
            val=coeff*SCALE
            lo.append(int(val.lower().floor().unique_fmpz()))
            hi.append(int(val.upper().ceil().unique_fmpz()))
        return np.array(lo,dtype=object),np.array(hi,dtype=object)


def enclose(cov,lo,hi):
    lower=np.maximum(cov,0)@lo+np.minimum(cov,0)@hi
    upper=np.maximum(cov,0)@hi+np.minimum(cov,0)@lo
    return lower,upper


def fractions(cov,nums):
    return np.asarray(nums/(SCALE*cov[:,0]),dtype=float)


def row_bound(base,grid):
    # Schur's symmetric row-sum bound, with modulation retained for real samples.
    low,high=base
    qlo,qhi=grid
    errors=np.maximum(abs(qhi-low),abs(high-qlo))
    return max(sum(errors[abs(i-j)] for j in range(D)) for i in range(D))


def run(directory):
    input_rows={}
    for rec in RECORDS:
        input_rows[rec],data=correlations(directory/f"{rec}.mat",rec)
        print("record",rec,"samples",len(data),"frames",len(input_rows[rec]))
    base=kernels(None)
    cut=len(input_rows[105])//2
    train=input_rows[105][:cut]
    # Freeze to a rational threshold after training on the first half of record 105.
    threshold=Fraction(round(float(np.quantile(fractions(train,enclose(train,*base)[0]),.9))*10**6),10**6)
    print("90th-percentile calibration threshold",threshold,float(threshold))
    held=np.vstack([input_rows[105][cut:],input_rows[118]])
    reference=enclose(held,*base)
    denominator=SCALE*held[:,0]
    target=threshold.numerator*denominator
    labels=reference[0]*threshold.denominator>target
    assert np.all(labels==(reference[1]*threshold.denominator>target))
    print("evaluation frames",len(held),"reference above threshold",sum(labels))
    for n in (5,6,7,8,9,10):
        N=2**n
        grid=kernels(N)
        bound=row_bound(base,grid)
        approx=enclose(held,*grid)
        raw=approx[0]*threshold.denominator>target
        assert np.all(raw==(approx[1]*threshold.denominator>target))
        backup=bound*held[:,0]
        above=(approx[0]-backup)*threshold.denominator>target
        below=(approx[1]+backup)*threshold.denominator<target
        assert np.all(labels[above]) and not np.any(labels[below])
        approx_f=fractions(held,approx[0])
        truth=fractions(held,reference[0])
        # The physical frequency sum is independently recomputed on 8 frames.
        freqs=.25+(np.arange(N//D)-(N//D-1)/2)/N
        dense=np.exp(-2j*np.pi*freqs[:,None]*np.arange(D))
        small=data[:8*D].reshape(-1,D)
        explicit=(abs(small@dense.T)**2).sum(axis=1)/(N*(small**2).sum(axis=1))
        local=input_rows[118][:8]
        np.testing.assert_allclose(explicit,fractions(local,enclose(local,*grid)[0]),atol=2e-15,rtol=0)
        print("N",N,"bins",N//D,"universal fraction error",float(Fraction(bound,SCALE)),
              "observed max",float(np.max(abs(approx_f-truth))),
              "unprotected decision errors",int(sum(raw!=labels)),
              "certified decisions",int(sum(above|below)),"fallback",int(sum(~(above|below))))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("record_directory",type=Path)
    run(p.parse_args().record_directory)

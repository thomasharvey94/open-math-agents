"""Independent marker and ridge replay on the 36 overlapping-impact windows."""
import argparse
import csv
from pathlib import Path
import numpy as np
from scipy.io import loadmat
from scipy.signal import hilbert
from threadpoolctl import threadpool_limits


def marker(x,rpm):
    spectrum=np.fft.rfft(x)
    freq=np.fft.rfftfreq(len(x),1/12000)
    band=np.fft.irfft(spectrum*((freq>=2000)&(freq<=4000)),n=len(x))
    env=abs(hilbert(band))
    match=abs(freq-5.4152*rpm/60)<=3
    return np.linalg.norm(np.fft.rfft(env)[match])/len(x)


def features(signals,ii):
    # Explicit columns, independent of the matrix layout in cross_record.py.
    return np.stack([channel[ii+lag] for j,channel in enumerate(signals)
                     for lag in range(-8,9) if j or lag],axis=1)


def checked(cache):
    table=Path(__file__).with_name('cross-record-repairs.csv')
    with table.open(newline='') as stream:
        values={(r['record'],int(r['start']),r['method']):float(r['marker_bias'])
                for r in csv.DictReader(stream) if r['placement']=='overlap'}
    assert len(values)==144
    okay=[0,0]
    for name in sorted({key[0] for key in values}):
        mat=loadmat(cache/(name+'.mat'))
        get=lambda s:next(v.ravel() for k,v in mat.items() if k.endswith(s))
        signals=[get(s) for s in ('_DE_time','_FE_time','_BA_time')]
        rpm=int(get('RPM').item())
        train=np.arange(8,32760)
        X=features(signals,train)
        mu,sd=X.mean(axis=0),X.std(axis=0)
        X=(X-mu)/sd
        y=signals[0][train]
        # Augmented least squares uses QR/SVD instead of normal equations.
        aug=np.vstack((X,np.eye(X.shape[1])*np.sqrt(1e-5*len(X))))
        theta=np.linalg.lstsq(aug,np.r_[y-y.mean(),np.zeros(X.shape[1])],rcond=None)[0]
        for start in (65536,81920,98304):
            target=signals[0][start:start+16384]
            loc=np.array([c-90+abs(target[c-90:c+91]).argmax() for c in range(620,15784,747)])
            true=marker(target,rpm)
            for j,label in enumerate(('time-linear','three-channel')):
                est=target.copy()
                est[loc]=((target[loc-1]+target[loc+1])/2 if j==0 else
                          y.mean()+(features(signals,start+loc)-mu)/sd@theta)
                bias=marker(est,rpm)/true-1
                assert abs(bias-values[name,start,label])<1e-11
                okay[j]+=int(abs(bias)<=.02)
    assert okay==[2,36]
    print('Independent Fourier-envelope and augmented least-squares checks matched all 72 marker changes.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('cache',type=Path)
    with threadpool_limits(1):
        checked(ap.parse_args().cache)

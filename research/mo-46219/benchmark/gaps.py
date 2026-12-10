"""Leave-load-and-defect-size-out prediction of contiguous drive-sensor gaps."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.io import loadmat
from threadpoolctl import threadpool_limits

sys.path.insert(0,str(Path(__file__).resolve().parent))
from despike import envelope_marker, rms
from transfer import sources_for


def inputs(channels, starts, length):
    # The whole missing drive block is excluded from every feature.
    outside = np.r_[np.arange(-8,0), np.arange(length,length+8)]
    columns = [channels[0][starts[:,None]+outside]]
    for channel in channels[1:]:
        columns.append(channel[starts[:,None]+np.arange(-8,length+8)])
    return np.column_stack(columns)


def fit_statistics(channels, length):
    starts = np.arange(8,32768-length-7,4)
    x = inputs(channels,starts,length)
    y = channels[0][starts[:,None]+np.arange(length)]
    return len(starts), x.sum(0),y.sum(0),x.T@x,x.T@y


def fit(stats, columns):
    n,sx,sy,xx,xy = (sum(entries) for entries in zip(*stats))
    mx,my = sx[:columns]/n, sy/n
    gram = xx[:columns,:columns]/n - np.outer(mx,mx)
    cross = xy[:columns]/n - np.outer(mx,my)
    beta = np.linalg.solve(gram+1e-5*np.diag(gram.diagonal()),cross)
    return my-mx@beta,beta


def run(cache):
    data,rpm = {},{}
    for rec in json.loads(Path(__file__).with_name('cross-record-sources.json').read_text()):
        path = cache/(rec['record']+'.mat')
        assert hashlib.sha256(path.read_bytes()).hexdigest()==rec['sha256']
        mat = loadmat(path)
        def get(s):
            return next(v.ravel() for k,v in mat.items() if k.endswith(s))
        data[rec['record']] = [get(s) for s in ('_DE_time','_FE_time','_BA_time')]
        rpm[rec['record']] = int(get('RPM').item())
    rows = []
    for length in (1,2,4,8,16,32,64):
        stats = {k:fit_statistics(v,length) for k,v in data.items()}
        for name,channels in data.items():
            training = [stats[k] for k in sources_for(name,data,'new-load-and-size')]
            coefs = {key:fit(training,width) for key,width in
                     [('drive-only',16),('three-channel',16+2*(length+16))]}
            weights = np.arange(1,length+1)/(length+1)
            for start in (65536,81920,98304):
                chunk = [v[start:start+16384] for v in channels]
                y = chunk[0]
                frequency = 5.4152*rpm[name]/60
                true_marker = envelope_marker(y,12000,frequency)
                peaks = np.array([k-90+abs(y[k-90:k+91]).argmax() for k in range(620,len(y)-600,747)])
                block_starts = peaks-length//2
                missing = block_starts[:,None]+np.arange(length)
                masked = y.copy()
                masked[missing] = np.nan
                observed = [masked,*chunk[1:]]
                x = inputs(observed,block_starts,length)
                assert np.isfinite(x).all()
                choices = {'time-linear': (1-weights)*masked[block_starts-1,None]
                           +weights*masked[block_starts+length,None]}
                for key,(intercept,beta) in coefs.items():
                    choices[key] = intercept+x[:,:len(beta)]@beta
                for key,values in choices.items():
                    out = masked.copy()
                    out[missing] = values
                    assert np.isfinite(out).all() and np.array_equal(out[np.isfinite(masked)],y[np.isfinite(masked)])
                    rows.append(dict(record=name,start=start,length=length,method=key,
                                     normalized_gap_rmse=rms((out-y)[missing].ravel())/rms(y),
                                     marker_bias=envelope_marker(out,12000,frequency)/true_marker-1))
    return rows


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cache',type=Path)
    p.add_argument('--csv',type=Path)
    args = p.parse_args()
    with threadpool_limits(1):
        rows = run(args.cache)
    if args.csv:
        with args.csv.open('w',newline='',encoding='utf8') as stream:
            writer = csv.DictWriter(stream,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    for length in (1,2,4,8,16,32,64):
        for key in ('time-linear','drive-only','three-channel'):
            group = [r for r in rows if r['method']==key and r['length']==length]
            bias = np.abs([r['marker_bias'] for r in group])
            print(length,key,sum(bias<=.02),round(np.median(bias)*100,3),round(max(bias)*100,3))

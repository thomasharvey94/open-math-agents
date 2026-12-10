"""Test the marker interval on held-out CWRU gaps and explicit perturbations."""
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
from check_cross_record import marker
from gaps import fit,fit_statistics,inputs,sources_for
from marker_interval import build


def explicit_failure(nominal,positions,radii,gradient,rpm,target=.02):
    # Exhibit a failing vector, without claiming to find the earliest failure.
    m = marker(nominal,rpm)
    direction = np.sign(gradient)*radii
    def trial(scale):
        for sign in (-1,1):
            perturbed = nominal.copy()
            perturbed[positions] += sign*scale*direction
            other = marker(perturbed,rpm)
            error = abs(m/other-1)
            if error>target:
                return sign,error
        return None
    lo,hi = 0.,.125
    while trial(hi) is None:
        lo,hi = hi,2*hi
        if hi>1024:
            raise ValueError("no witness found")
    for _ in range(18):
        mid = (hi+lo)/2
        if trial(mid) is None:
            lo = mid
        else:
            hi = mid
    sign,error = trial(hi)
    return hi,sign,error


def evaluate(cache):
    data,speeds = {},{}
    for rec in json.loads(Path(__file__).with_name('cross-record-sources.json').read_text()):
        path = cache/(rec['record']+'.mat')
        assert hashlib.sha256(path.read_bytes()).hexdigest()==rec['sha256']
        mat = loadmat(path)
        def get(s):
            return next(v.ravel() for k,v in mat.items() if k.endswith(s))
        data[rec['record']] = [get(s) for s in ('_DE_time','_FE_time','_BA_time')]
        speeds[rec['record']] = int(get('RPM').item())
    results = []
    for length in (1,4,8):
        stats = {k:fit_statistics(v,length) for k,v in data.items()}
        for name,channels in data.items():
            source = sources_for(name,data,'new-load-and-size')
            intercept,beta = fit([stats[k] for k in source],16+2*(length+16))
            rpm = speeds[name]
            for start in (65536,81920,98304):
                chunk = [x[start:start+16384] for x in channels]
                y = chunk[0]
                peaks = np.array([k-90+abs(y[k-90:k+91]).argmax() for k in range(620,len(y)-600,747)])
                begins = peaks-length//2
                blocks = begins[:,None]+np.arange(length)
                positions = blocks.ravel()
                repair = y.copy()
                repair[positions] = np.nan
                repair[blocks] = intercept+inputs([repair,*chunk[1:]],begins,length)@beta
                rms = np.linalg.norm(repair)/np.sqrt(len(repair))
                radii = np.full(len(positions),rms)
                bound = build(repair,positions,radii,12000,5.4152*rpm/60)
                assert abs(bound.nominal-marker(repair,rpm))<1e-12
                safe = bound.admissible()
                # Numerical guard margin for reported design values. The theorem
                # concerns exact arithmetic; this replay uses double precision.
                safe *= .999999
                witness,sign,error = explicit_failure(repair,positions,radii,bound.gradient,rpm)
                actual_radius = np.max(abs(repair[positions]-y[positions]))/rms
                actual_error = abs(bound.nominal/marker(y,rpm)-1)
                assert actual_error <= bound.relative_bound(actual_radius)+1e-10
                assert safe<witness and error>.02
                rng = np.random.default_rng(46219+start+length)
                for direction in (np.sign(bound.gradient),-np.sign(bound.gradient),
                                  rng.choice([-1,1],size=len(positions))):
                    test = repair.copy()
                    test[positions] += safe*radii*direction
                    assert abs(bound.nominal/marker(test,rpm)-1)<=.02
                # Check the adjoint gradient independently by a central difference.
                direction = rng.standard_normal(len(positions))
                plus,minus = repair.copy(),repair.copy()
                plus[positions] += 1e-7*rms*direction
                minus[positions] -= 1e-7*rms*direction
                numerical = (marker(plus,rpm)-marker(minus,rpm))/(2e-7*rms)
                np.testing.assert_allclose(numerical,bound.gradient@direction,rtol=2e-5,atol=2e-8)
                results.append(dict(record=name,start=start,length=length,safe_radius_rms=safe,
                                    failing_radius_rms=witness,witness_sign=sign,witness_error=error,
                                    actual_radius_rms=actual_radius,actual_marker_error=actual_error))
    return results


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cache',type=Path)
    parser.add_argument('--csv',type=Path)
    args = parser.parse_args()
    with threadpool_limits(1):
        rows = evaluate(args.cache)
    if args.csv:
        with args.csv.open('w',newline='',encoding='utf8') as f:
            w = csv.DictWriter(f,fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)
    for length in (1,4,8):
        g = [r for r in rows if r['length']==length]
        for field in ('safe_radius_rms','failing_radius_rms','actual_radius_rms'):
            values = [r[field] for r in g]
            print(length,field,np.min(values),np.median(values),np.max(values))
        print(length,'observed intervals narrow enough', sum(r['actual_radius_rms']<=r['safe_radius_rms'] for r in g))

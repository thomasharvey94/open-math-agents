"""Cross-condition, offline CWRU repair with no target training or calibration."""
import argparse
import csv
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.io import loadmat
from threadpoolctl import threadpool_limits

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cross_record import alarms, design
from despike import envelope_marker, rms


@dataclass
class Sums:
    n: int
    sx: np.ndarray
    sy: float
    xx: np.ndarray
    xy: np.ndarray


def sufficient(channels):
    interior = np.arange(8, 32760)
    x = design(channels, interior, True)
    y = channels[0][interior]
    return Sums(len(y), x.sum(0), y.sum(), x.T @ x, x.T @ y)


def coefficients(sources, stats):
    count = sum(stats[k].n for k in sources)
    mx = sum(stats[k].sx for k in sources) / count
    my = sum(stats[k].sy for k in sources) / count
    cov = sum(stats[k].xx for k in sources)/count - np.outer(mx,mx)
    cross = sum(stats[k].xy for k in sources)/count - mx*my
    # Equivalent to ridge 1e-5 after centering and scaling all feature columns.
    beta = np.linalg.solve(cov + 1e-5*np.diag(cov.diagonal()), cross)
    return my - mx@beta, beta


def mad(x):
    value = np.median(np.abs(x-np.median(x)))
    if value <= 0:
        raise ValueError("zero median absolute deviation")
    return value


def residuals(channels, coef):
    index = np.arange(8,len(channels[0])-8)
    prediction = coef[0] + design(channels,index,True) @ coef[1]
    scores = np.zeros(len(channels[0]))
    scores[index] = abs(channels[0][index] - prediction)
    return scores, prediction


def sources_for(target, keys, protocol):
    size, load = target.split('_')
    pairs = {k:k.split('_') for k in keys}
    if protocol == 'new-load':
        return [k for k,(s,l) in pairs.items() if l!=load]
    if protocol == 'new-size':
        return [k for k,(s,l) in pairs.items() if s!=size]
    return [k for k,(s,l) in pairs.items() if s!=size and l!=load]


def audit(cache):
    data, speeds, stats = {}, {}, {}
    manifest = json.loads(Path(__file__).with_name('cross-record-sources.json').read_text())
    for record in manifest:
        name = record['record']
        path = cache / (name+'.mat')
        assert hashlib.sha256(path.read_bytes()).hexdigest() == record['sha256']
        mat = loadmat(path)
        def channel(suffix):
            return next(v.ravel() for k,v in mat.items() if k.endswith(suffix))
        data[name] = [channel(s) for s in ('_DE_time','_FE_time','_BA_time')]
        speeds[name] = int(channel('RPM').item())
        stats[name] = sufficient(data[name])
    rows = []
    for target, channels in data.items():
        for mode in ('new-load','new-size','new-load-and-size'):
            source = sources_for(target,data,mode)
            assert target not in source and len(source) == {'new-load':9,'new-size':8,'new-load-and-size':6}[mode]
            coef = coefficients(source,stats)
            raw_max, scaled_max = 0., 0.
            for name in source:
                cal = [x[32768:49152] for x in data[name]]
                top = residuals(cal,coef)[0].max()
                raw_max = max(raw_max,top)
                scaled_max = max(scaled_max,top/mad(cal[0]))
            for start in (65536,81920,98304):
                clean = [x[start:start+16384] for x in channels]
                y = clean[0]
                frequency = 5.4152*speeds[target]/60
                truth = envelope_marker(y,12000,frequency)
                peaks = np.array([i-90+abs(y[i-90:i+91]).argmax() for i in range(620,len(y)-600,747)])
                for amp in (0,2,10):
                    observed = y.copy()
                    loc = peaks if amp else np.empty(0,dtype=int)
                    observed[loc] += amp*rms(y)*(-1.)**np.arange(len(loc))
                    segments = [observed,*clean[1:]]
                    scores, prediction = residuals(segments,coef)
                    for cutoff,indices in [('confirmed',loc),('source-max',alarms(scores,raw_max)),
                                            ('scaled-source-max',alarms(scores,scaled_max*mad(observed)))]:
                        repaired = observed.copy()
                        repaired[indices] = prediction[indices-8]
                        hits = np.intersect1d(indices,loc).size
                        changed_clean = np.count_nonzero((repaired!=y) & ~np.isin(np.arange(len(y)),loc))
                        assert changed_clean <= len(indices)-hits
                        rows.append(dict(record=target,source_records=len(source),holdout=mode,start=start,
                                         amplitude_rms=amp,tagging=cutoff,injected=len(loc),hits=hits,
                                         changed_clean=changed_clean,
                                         marker_bias=envelope_marker(repaired,12000,frequency)/truth-1,
                                         signal_nrmse=rms(repaired-y)/rms(y)))
    return rows


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cache',type=Path)
    p.add_argument('--csv',type=Path)
    args = p.parse_args()
    with threadpool_limits(1):
        rows = audit(args.cache)
    if args.csv:
        with args.csv.open('w',newline='',encoding='utf8') as stream:
            writer = csv.DictWriter(stream,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    for mode in ('new-load','new-size','new-load-and-size'):
        for cut in ('confirmed','source-max','scaled-source-max'):
            for amp in (0,2,10):
                group = [r for r in rows if (r['holdout'],r['tagging'],r['amplitude_rms'])==(mode,cut,amp)]
                bias = np.abs([r['marker_bias'] for r in group])
                print(mode,cut,amp,len(group),int(sum(bias<=.02)),round(np.median(bias)*100,4),
                      sum(r['hits'] for r in group),sum(r['changed_clean'] for r in group))

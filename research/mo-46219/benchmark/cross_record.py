"""Replay tagged repair and candidate tagging on 12 CWRU inner-race records."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import sys
from urllib.request import Request,urlopen
from urllib.parse import urlsplit

import numpy as np
from scipy.io import loadmat
from threadpoolctl import threadpool_limits

sys.path.insert(0,str(Path(__file__).resolve().parent))
from despike import analyze,bank,edit_mask,envelope_marker,frozen_samples,interpolate,rms


def design(channels,indices,auxiliary):
    # Eight preceding and eight following trusted drive samples. At a tagged
    # centre this excludes the value to be reconstructed.
    offsets=np.r_[np.arange(-8,0),np.arange(1,9)]
    data=[channels[0][indices[:,None]+offsets]]
    if auxiliary:
        for other in channels[1:]:
            data.append(other[indices[:,None]+np.arange(-8,9)])
    return np.column_stack(data)


def fit(channels,auxiliary):
    train=np.arange(8,32768-8)
    X=design(channels,train,auxiliary)
    mu=X.mean(axis=0)
    sd=X.std(axis=0)
    X=(X-mu)/sd
    y=channels[0][train]
    intercept=float(y.mean())
    coeff=np.linalg.solve(X.T@X+1e-5*len(y)*np.eye(X.shape[1]),X.T@(y-intercept))
    def predict(segment,index):
        return intercept+((design(segment,index,auxiliary)-mu)/sd)@coeff
    return predict


def alarms(scores,threshold):
    # Collapse adjacent filter responses to the strongest candidate within
    # eight samples. Candidate indices are returned sorted in signal order.
    indices=np.flatnonzero(scores>threshold)
    used=np.zeros(len(scores),dtype=bool)
    selected=[]
    for i in indices[np.argsort(-scores[indices],kind='stable')]:
        if not used[i]:
            selected.append(int(i))
            used[max(0,i-8):min(len(used),i+9)]=True
    return np.array(sorted(selected),dtype=int)


def residual(segment,kind,predict):
    n=len(segment[0])
    interior=np.arange(8,n-8)
    scores=np.zeros(n)
    if kind=='amplitude':
        scores[interior]=np.abs(segment[0][interior])
    else:
        scores[interior]=np.abs(segment[0][interior]-predict(segment,interior))
    return scores


def one_record(record,channels,rpm):
    de=channels[0]
    models={k:fit(channels,k=='three-channel') for k in ('drive-only','three-channel')}
    detectors={'amplitude':None,**models}
    cal=[x[32768:49152] for x in channels]
    threshold={}
    for k,f in detectors.items():
        scores=residual(cal,k,f)[8:-8]
        threshold[k]={'q999':float(np.quantile(scores,0.999,method='higher')),
                      'calibration-max':float(scores.max())}
    filters=bank(16384)
    gain=np.sum(abs(filters)**2,axis=0)
    outcomes=[]
    tags_out=[]
    blind_out=[]
    for start in (65536,81920,98304):
        clean=[x[start:start+16384] for x in channels]
        y=clean[0]
        assert len(y)==16384
        base=np.arange(620,len(y)-600,747)
        locs={'spaced':base,'overlap':np.array([k-90+np.argmax(np.abs(y[k-90:k+91])) for k in base])}
        truth=envelope_marker(y,12000,5.4152*rpm/60)
        assert truth>0
        for placement,loc in locs.items():
            for mult in (2,10):
                amp=mult*rms(y)*(-1.)**np.arange(len(loc))
                observed=y.copy()
                observed[loc]+=amp
                segment=[observed,*clean[1:]]
                for k,f in detectors.items():
                    scores=residual(segment,k,f)
                    for policy,cutoff in threshold[k].items():
                        picked=alarms(scores,cutoff)
                        hits=int(np.isin(picked,loc).sum())
                        # Ground truth is exact injected sample position. A neighbor
                        # does not earn a hit and counts as one extra repair tag.
                        tags_out.append((record,start,placement,mult,k,policy,len(loc),hits,len(picked)-hits))
                        if k=='three-channel' and policy=='calibration-max':
                            repaired=observed.copy()
                            repaired[picked]=f(segment,picked)
                            clean_mask=np.ones(len(y),dtype=bool)
                            clean_mask[loc]=False
                            for label,x in [('unrepaired',observed),('automatic',repaired)]:
                                bias=envelope_marker(x,12000,5.4152*rpm/60)/truth-1
                                blind_out.append((record,start,placement,mult,label,float(bias),
                                    int(np.count_nonzero(x[clean_mask]!=y[clean_mask])),
                                    float(rms(x-y)/rms(y))))
                if mult!=10:
                    continue
                raw=analyze(observed,filters)
                mask=edit_mask(len(y),loc,amp,.001*rms(y))
                edited=np.stack([interpolate(v,bad) for v,bad in zip(raw,mask)])
                wav=frozen_samples(observed,loc,edited,filters,gain)
                keep=np.ones(len(y),dtype=bool)
                keep[loc]=False
                methods={'time-linear':interpolate(observed,~keep),'wavelet-frozen':wav}
                for k,fun in models.items():
                    tmp=observed.copy()
                    tmp[loc]=fun(segment,loc)
                    methods[k]=tmp
                for k,estimate in methods.items():
                    assert np.array_equal(estimate[keep],y[keep])
                    bias=envelope_marker(estimate,12000,5.4152*rpm/60)/truth-1
                    error=rms((estimate-y)[loc])/rms(y)
                    outcomes.append((record,start,placement,k,len(loc),float(error),float(bias)))
    return outcomes,tags_out,blind_out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('cache',type=Path)
    ap.add_argument('--download',action='store_true')
    ap.add_argument('--csv-prefix',type=Path)
    args=ap.parse_args()
    manifest=json.loads(Path(__file__).with_name('cross-record-sources.json').read_text())
    if args.download:
        args.cache.mkdir(parents=True,exist_ok=True)
    tests,tagrows,blindrows=[],[],[]
    for file in manifest:
        name=file['record']
        path=args.cache/(name+'.mat')
        if args.download and not path.exists():
            uri=file['url']
            assert urlsplit(uri).hostname in ('engineering.case.edu','case.edu') and uri.startswith('https://')
            with urlopen(Request(uri,headers={'User-Agent':'CWRU-research-replay'}),timeout=45) as response:
                data=response.read()
            assert hashlib.sha256(data).hexdigest()==file['sha256']
            path.write_bytes(data)
        assert hashlib.sha256(path.read_bytes()).hexdigest()==file['sha256']
        mat=loadmat(path)
        get=lambda suffix:next(v.ravel() for key,v in mat.items() if key.endswith(suffix))
        rows,counts,blind=one_record(name,[get(s) for s in ('_DE_time','_FE_time','_BA_time')],int(get('RPM').item()))
        tests.extend(rows)
        tagrows.extend(counts)
        blindrows.extend(blind)
    for where in ('spaced','overlap'):
        for method in ('time-linear','wavelet-frozen','drive-only','three-channel'):
            ss=[a for a in tests if a[2:4]==(where,method)]
            bias=np.array([a[-1] for a in ss])
            print(where,method,'pass',int(np.sum(abs(bias)<=0.02)),'/',len(ss),
                  'median absolute bias',round(float(np.median(abs(bias))),6),
                  'median normalized tagged RMSE',round(float(np.median([r[-2] for r in ss])),5))
        for mult in (2,10):
            for method in ('amplitude','drive-only','three-channel'):
                for policy in ('q999','calibration-max'):
                    ss=[a for a in tagrows if a[2:6]==(where,mult,method,policy)]
                    print('tagging',where,mult,method,policy,'true / total / extra',
                          sum(r[7] for r in ss),sum(r[6] for r in ss),sum(r[8] for r in ss))
            for method in ('unrepaired','automatic'):
                ss=[a for a in blindrows if a[2:5]==(where,mult,method)]
                print('end-to-end',where,mult,method,'pass',
                      sum(abs(r[5])<=.02 for r in ss),'of',len(ss),
                      'median absolute bias',round(float(np.median([abs(r[5]) for r in ss])),6),
                      'extra changed',sum(r[6] for r in ss))
    if args.csv_prefix:
        for suffix,head,rows in (
              ('repairs',('record','start','placement','method','tags','tag_nrmse','marker_bias'),tests),
              ('tags',('record','start','placement','amplitude_rms','method','policy','tags','hits','extra'),tagrows),
              ('blind',('record','start','placement','amplitude_rms','method','marker_bias','extra_changed','nrmse'),blindrows)):
            path=args.csv_prefix.with_name(args.csv_prefix.name+'-'+suffix+'.csv')
            with path.open('w',newline='',encoding='utf8') as stream:
                table=csv.writer(stream)
                table.writerow(head)
                table.writerows(rows)


if __name__=='__main__':
    with threadpool_limits(1):
        main()

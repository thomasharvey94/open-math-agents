"""Exact random-split guarantee for an ordered detector on a finite background."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil,comb
from collections import Counter
from pathlib import Path
import json,sys
import numpy as np
from sklearn.datasets import load_digits


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def failure(cal,held,r,k):
    """Chance of k held-out examples before calibration example r+1."""
    assert 0<=r<cal and 1<=k<=held
    length=r+k
    return Q(sum(choose(cal,j)*choose(held,length-j) for j in range(r+1)),
             comb(cal+held,length))


def budget(cal,held,epsilon,delta):
    k=ceil(epsilon*held)
    best=-1
    for r in range(cal):
        if failure(cal,held,r,k)>delta:
            break
        best=r
    return best


def validate():
    # Count all calibration splits explicitly at small sizes, including
    # the most accepting rank order (one distinguishable example per bin).
    for m,n in ((2,3),(4,5),(5,4)):
        for r in range(m):
            counts=Counter()
            for chosen in combinations(range(m+n),m):
                number_held_before_next=chosen[r]-r
                counts[number_held_before_next]+=1
            for k in range(1,n+1):
                assert failure(m,n,r,k)==Q(sum(v for h,v in counts.items() if h>=k),comb(m+n,m))


def accepted_bins(order,cal_counts,r):
    if r<0: return set()
    selected=set()
    spent=0
    for index in order:
        spent+=int(cal_counts[index])
        if spent>r:
            break
        selected.add(int(index))
    return selected


def audit():
    images,labels=load_digits(return_X_y=True)
    gen=np.random.default_rng(356)
    blocks=[gen.permutation(np.flatnonzero(labels==d))[:174] for d in range(10)]
    train=np.concatenate([b[:84] for b in blocks])
    centers=np.stack([images[train][labels[train]==d].mean(0) for d in range(10)])
    dist=((images[:,None,:]-centers)**2).sum(2)
    r=budget(405,405,Q(1,20),Q(1,200))
    assert 0<=r<20
    results=[]
    for digit in range(10):
        margin=np.delete(dist,digit,axis=1).min(1)-dist[:,digit]
        cuts=np.unique(np.quantile(margin[train],np.arange(1,12)/12))
        code=2*np.searchsorted(cuts,margin)+(dist[:,digit]>np.median(dist[train,digit]))
        bins=2*(len(cuts)+1)
        positives=train[labels[train]==digit]
        negatives=train[labels[train]!=digit]
        P=np.bincount(code[positives],minlength=bins)
        B=np.bincount(code[negatives],minlength=bins)
        # Common class-normalization factors cancel. Smoothing is fixed at 1/2.
        # The deterministic tie-break on bin number is independent of the split.
        order=sorted(range(bins),key=lambda i:(-Q(2*int(P[i])+1,2*int(B[i])+1),i))
        pool=np.concatenate([b[84:] for j,b in enumerate(blocks) if j!=digit])
        perm=np.random.default_rng(119318+digit).permutation(pool)
        cal,held=perm[:405],perm[405:]
        signal=blocks[digit][84:]
        assert len(signal)==90 and len(held)==405 and not set(cal)&set(held)
        C=np.bincount(code[cal],minlength=bins)
        row={'digit':digit}
        for label,limit in [('certified',r),('empirical',20)]:
            accept=accepted_bins(order,C,limit)
            a=sorted(accept)
            row[label]={'bins':a,'calibration_false':int(C[a].sum()),
                        'held_false':int(np.isin(code[held],a).sum()),
                        'held_true':int(np.isin(code[signal],a).sum())}
        results.append(row)
    return {'calibration_per_digit':405,'holdout_background_per_digit':405,
            'holdout_signal_per_digit':90,'family_error_budget':'1/20','strict_false_budget':'1/20',
            'per_digit_calibration_allowance':r,
            'per_digit_failure_bound':str(failure(405,405,r,21)),
            'next_allowance_bound':str(failure(405,405,r+1,21)),'results':results}


if __name__=='__main__':
    validate()
    print(json.dumps(audit(),indent=2))

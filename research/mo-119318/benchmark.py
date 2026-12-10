"""Synthetic telemetry and measured optical handwriting recognition."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sys

import numpy as np
from sklearn.datasets import load_digits

sys.path.insert(0,str(Path(__file__).resolve().parent))
from detector import design


def telemetry():
    # Four equally likely amplitude levels, independent centered Binomial(12,1/2)
    # noise and two-unit ADC steps with exact integer probability numerators.
    levels = (-6,-2,2,6)
    codes = range(-6,7)
    laws = []
    for symbol in levels:
        counts = {v:0 for v in codes}
        for i in range(13):
            counts[(symbol+i-6)//2] += comb(12,i)
        laws.append(counts)
    rows = []
    for target in range(4):
        p = [laws[target][v] for v in codes]
        q = [sum(row[v] for i,row in enumerate(laws) if i!=target) for v in codes]
        for eps in (Fraction(1,100),Fraction(3,125),Fraction(1,20)):
            r = design(p,q,eps)
            possibilities = [(sum(p[j] for j in range(len(p)) if mask>>j&1),
                              sum(q[j] for j in range(len(p)) if mask>>j&1))
                             for mask in range(1<<len(p))]
            assert max(g for g,c in possibilities if Fraction(c,sum(q))<eps)==r.power*sum(p)
            rows.append({'symbol':levels[target],'epsilon':str(eps),'accepted_codes':[codes[j] for j in r.accepted],
                         'false_alarm':str(r.false_probability),'power':str(r.power),
                         'rounded_threshold':str(r.prefix_power),'deterministic_upper':str(r.upper_power),
                         'randomized_supremum':str(r.relaxed_supremum)})
    return rows


def handwriting():
    images,y = load_digits(return_X_y=True)
    rng = np.random.default_rng(356)
    # Equal class counts make the negative reference an equal mixture of the
    # nine other digits, matching the problem. Three disjoint sets per class.
    blocks = [rng.permutation(np.flatnonzero(y==i))[:174] for i in range(10)]
    train,cal,test = [np.concatenate([b[sl] for b in blocks])
                      for sl in (slice(0,84),slice(84,129),slice(129,174))]
    centers = np.stack([images[train][y[train]==k].mean(axis=0) for k in range(10)])
    dist = np.square(images[:,None,:]-centers[None,:,:]).sum(axis=2)
    results = []
    for k in range(10):
        other = np.delete(dist,k,axis=1).min(axis=1)
        margin = other-dist[:,k]
        # Fixed 12-by-2 quantizer fitted on the training split only.
        cuts = np.unique(np.quantile(margin[train],np.arange(1,12)/12))
        distance_cut = np.median(dist[train,k])
        code = 2*np.searchsorted(cuts,margin)+(dist[:,k]>distance_cut)
        n = 2*(len(cuts)+1)
        def histogram(which):
            return tuple(np.bincount(code[which][mask],minlength=n)
                         for mask in (y[which]==k,y[which]!=k))
        p,q = histogram(cal)
        a,b = histogram(test)
        detector = design(p,q,Fraction(1,20))
        accepted = list(detector.accepted)
        # Thresholds on the same fitted margin quantizer omit the distance bit.
        choices = [list(range(2*j,n)) for j in range(len(cuts)+2)]
        threshold = max((bins for bins in choices if 20*int(q[bins].sum())<sum(q)),
                        key=lambda bins:(int(p[bins].sum()),-int(q[bins].sum())))
        false = int(b[accepted].sum())
        true = int(a[accepted].sum())
        results.append({'digit':k,'accepted_codes':accepted,'calibration_false':int(q[accepted].sum()),
                        'calibration_true':int(p[accepted].sum()),
                        'calibration_fractional_upper_power':str(detector.upper_power),
                        'holdout_false':false,'holdout_true':true,
                        'threshold_calibration_true':int(p[threshold].sum()),
                        'threshold_calibration_false':int(q[threshold].sum()),
                        'threshold_holdout_true':int(a[threshold].sum()),
                        'threshold_holdout_false':int(b[threshold].sum())})
    return {'source':'UCI Optical Recognition of Handwritten Digits; sklearn load_digits',
            'training':840,'calibration':450,'holdout':450,
            'reference_signal_per_class':45,'reference_competing_per_class':405,
            'epsilon':'1/20','cases':results}


if __name__=='__main__':
    print(json.dumps({'telemetry':telemetry(),'handwriting':handwriting()},indent=2))

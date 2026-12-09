"""Choose four monitoring sites for estimating the same four unobserved sites."""
import argparse
from datetime import datetime
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.linalg import solve_discrete_are
from replay import hourly,fit


def layout_score(test, target, observed, alpha, Q, mean, mask, available):
    n = len(mean)
    H = np.eye(n)[list(observed)]
    R = 100*np.eye(len(observed))
    P = solve_discrete_are(np.eye(n)*alpha,H.T,Q,R)
    K = np.linalg.solve(H@P@H.T+R,H@P).T
    post = P-K@H@P
    theoretical = np.sqrt(np.mean(post.diagonal()[target]))
    estimate = np.zeros(n)
    daily = np.zeros((len(test)+23)//24)
    reads = list(observed)
    for index,sample in enumerate(test):
        if available[index]:
            pred = alpha*estimate
            estimate = pred+K@(sample[reads]-mean[reads]-pred[reads])
        else:
            estimate[:] = 0.
        used = mask[index]
        if used.any():
            errors = (estimate[target]+mean[target]-sample[target])[used]
            daily[index//24] += errors@errors
    return theoretical,np.sqrt(daily.sum()/mask.sum()),daily


def run(archive):
    start, names, all_samples = hourly(archive)
    split = (datetime(2016,3,1)-start).days*24
    train,test = all_samples[:split],all_samples[split:]
    mean,alpha,Q,_ = fit(train)
    target = [1,4,7,10]
    choices = [i for i in range(12) if i not in target]
    counts = []
    age = 0
    available = np.isfinite(test[:,choices]).all(axis=1)
    for present in available:
        age = age+1 if present else 0
        counts.append(age)
    mask = (np.asarray(counts)[:,None]>=24) & np.isfinite(test[:,target])
    rows = [(layout_score(test,target,subset,alpha,Q,mean,mask,available),subset)
            for subset in combinations(choices,4)]
    model = sorted(rows,key=lambda r:r[0][0])
    field = sorted(rows,key=lambda r:r[0][1])
    baseline = next(r for r in rows if r[1]==tuple(choices[::2]))
    print("fixed unobserved targets:",", ".join(names[i] for i in target))
    print("shared scored hourly readings:",mask.sum(),"layouts:",len(rows))
    for label,(scores,subset) in [("training-model choice",model[0]),("fixed baseline",baseline),
                                  ("held-out hindsight",field[0])]:
        print(label, ", ".join(names[i] for i in subset),
              "model and held-out RMS", *(round(s,3) for s in scores[:2]),
              "held-out rank",1+next(i for i,r in enumerate(field) if r[1]==subset))
    daily = np.array([r[0][2] for r in rows])
    winner = next(i for i,r in enumerate(rows) if r[1]==model[0][1])
    base = next(i for i,r in enumerate(rows) if r[1]==baseline[1])
    days = daily.shape[1]
    for block in (7,28):
        rng = np.random.default_rng(425432+block)
        scores = []
        wins = 0
        for _ in range(2000):
            starts = rng.integers(0,days,size=(days+block-1)//block)
            sampled = ((starts[:,None]+np.arange(block))%days).ravel()[:days]
            total = daily[:,sampled].sum(axis=1)
            wins += int(np.argmin(total)==winner)
            scores.append(100*(1-np.sqrt(total[winner]/total[base])))
        print("Circular day block",block,"training-selected layout wins",
              f"{wins}/2000", "relative RMSE reduction vs fixed baseline, 2.5/50/97.5 percentiles:",
              np.round(np.percentile(scores,[2.5,50,97.5]),2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    run(parser.parse_args().archive)

"""Filter observed stations and estimate withheld stations in the Beijing UCI series."""
import argparse
import csv
from dataclasses import dataclass
from datetime import datetime, timedelta
from hashlib import sha256
from io import BytesIO, TextIOWrapper
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

import numpy as np
from scipy.linalg import cholesky, solve_discrete_are, solve_discrete_lyapunov, solve_triangular


ARCHIVE = "b04da438b2f331ac0ffd45aebdfec0d20d2367feb5f6948c4b1f7ce1191e33c4"


def hourly(archive):
    if sha256(archive.read_bytes()).hexdigest() != ARCHIVE:
        raise ValueError("expected the UCI dataset archive with the documented hash")
    with ZipFile(archive) as outer:
        original = outer.read("PRSA2017_Data_20130301-20170228.zip")
    start = datetime(2013, 3, 1)
    stations, columns = [], []
    with ZipFile(BytesIO(original)) as records:
        for file in sorted(n for n in records.namelist() if n.endswith(".csv")):
            values = []
            station = None
            for row in csv.DictReader(TextIOWrapper(records.open(file), encoding="utf8")):
                t = datetime(*(int(row[k]) for k in ("year", "month", "day", "hour")))
                if t != start + timedelta(hours=len(values)):
                    raise ValueError("station hourly index mismatch")
                if station is None:
                    station = row["station"]
                if station != row["station"]:
                    raise ValueError("ambiguous station identity")
                values.append(np.nan if row["PM2.5"] == "NA" else float(row["PM2.5"]))
            stations.append(station)
            columns.append(values)
    if len(stations) != 12 or len(set(stations)) != 12:
        raise ValueError("unexpected station set")
    return start, stations, np.array(columns).T


def fit(train):
    valid = np.isfinite(train).all(axis=1)
    mean = train[valid].mean(axis=0)
    consecutive = valid[1:] & valid[:-1]
    x = train[:-1][consecutive] - mean
    y = train[1:][consecutive] - mean
    alpha = np.sum(x*y) / np.sum(x*x)
    if not 0 < alpha < 1:
        raise ValueError("stable positive persistence expected")
    errors = y - alpha*x
    process = errors.T @ errors / len(errors)
    return mean, alpha, process, len(errors)


@dataclass
class Gain:
    name: str
    multiplies: int
    matrix: np.ndarray
    apply: object


def low_rank(K, L, rank):
    left, singular, right = np.linalg.svd(K @ L, full_matrices=False)
    second = left[:, :rank]*singular[:rank]
    first = solve_triangular(L.T, right[:rank].T, lower=False).T
    return Gain(f"rank-{rank}", sum(K.shape)*rank, second@first, lambda v: second@(first@v))


def row_sparse(K, S, size):
    n, m = K.shape
    cross = K @ S
    indices = np.zeros((n,size),dtype=int)
    values = np.zeros((n,size))
    scores = np.full(n, -np.inf)
    for subset in combinations(range(m), size):
        ix = list(subset)
        coefficients = np.linalg.solve(S[np.ix_(ix, ix)], cross[:, ix].T).T
        explained = np.sum(cross[:, ix]*coefficients, axis=1)
        better = explained > scores
        indices[better] = ix
        values[better] = coefficients[better]
        scores[better] = explained[better]
    full = np.zeros_like(K)
    np.put_along_axis(full,indices,values,axis=1)
    return Gain(f"sparse-{size}", n*size, full, lambda v: (values*v[indices]).sum(axis=1))


def hybrid(K, S, L, rank):
    best = None
    # Both conditional minimizations are exact. Joint optimization is local.
    for initial in (K, np.zeros_like(K)):
        sparse = row_sparse(initial,S,1)
        previous = np.inf
        for _ in range(120):
            low = low_rank(K-sparse.matrix,L,rank)
            sparse = row_sparse(K-low.matrix,S,1)
            matrix = low.matrix+sparse.matrix
            objective = np.linalg.norm((K-matrix)@L)**2
            if objective > previous + 1e-8:
                raise ValueError("alternating fit increased surrogate loss")
            if previous-objective <= 1e-10*max(1.,objective):
                break
            previous = objective
        combined = Gain(f"sparse-1+rank-{rank}",sparse.multiplies+low.multiplies,matrix,
                        lambda v, a=low, b=sparse: a.apply(v)+b.apply(v))
        if best is None or objective < best[0]:
            best = (objective,combined)
    return best[1]


def gains(K, S):
    yield Gain("dense", K.size, K, lambda v: K@v)
    L = cholesky(S, lower=True)
    for rank in (1, 2, 3):
        yield low_rank(K,L,rank)
    for size in (1, 2, 3, 4):
        yield row_sparse(K,S,size)
    for rank in (1,2):
        yield hybrid(K,S,L,rank)


def covariance(alpha, Q, H, R, K, S, Ppost, A):
    I = np.eye(len(Q))
    propagation = (I-A@H)*alpha
    if max(abs(np.linalg.eigvals(propagation))) >= 1:
        raise ValueError("candidate filter is unstable")
    diff = A-K
    excess = solve_discrete_lyapunov(propagation, diff@S@diff.T)
    direct = solve_discrete_lyapunov(propagation, (I-A@H)@Q@(I-A@H).T+A@R@A.T)
    if not np.allclose(direct, Ppost+excess, atol=1e-8) or np.linalg.eigvalsh(excess)[0] < -1e-9:
        raise ValueError("independent covariance decomposition disagrees")
    return excess


def run(archive):
    start, stations, samples = hourly(archive)
    split = (datetime(2016, 3, 1)-start).days*24
    mean, alpha, Q, pairs = fit(samples[:split])
    known = np.arange(0, len(stations), 2)
    hidden = np.arange(1, len(stations), 2)
    H = np.eye(len(stations))[known]
    # Declared noise scenario for an engineering comparison, independent of the fit.
    R = np.eye(len(known))*10.**2
    P = solve_discrete_are(np.eye(len(stations))*alpha, H.T, Q, R)
    S = H@P@H.T+R
    K = np.linalg.solve(S, H@P).T
    Ppost = P-K@S@K.T
    print("Fixed observed stations:", ", ".join(stations[i] for i in known))
    print("Withheld stations:", ", ".join(stations[i] for i in hidden))
    print(f"Training hourly pairs {pairs}, persistence {alpha:.6f}")
    print("method,multiplies,model_extra_rms_hidden,field_rmse_hidden,field_diff_rms_hidden,scored_readings")
    reference = None
    for candidate in gains(K, S):
        A = candidate.matrix
        for v in np.eye(len(known)):
            np.testing.assert_allclose(candidate.apply(v), A@v, atol=2e-13)
        excess = covariance(alpha, Q, H, R, K, S, Ppost, A)
        trace_rms = np.sqrt(max(0., np.mean(excess.diagonal()[hidden])))
        est = np.zeros(len(stations))
        series = []
        counts = []
        age = 0
        for sample in samples[split:]:
            if not np.isfinite(sample[known]).all():
                est = np.zeros_like(est)
                age = 0
            else:
                age += 1
                pred = alpha*est
                est = pred+candidate.apply(sample[known]-mean[known]-pred[known])
            series.append(est[hidden]+mean[hidden])
            counts.append(age)
        series = np.array(series)
        target = samples[split:, hidden]
        mask = (np.array(counts)[:, None] >= 24) & np.isfinite(target)
        if reference is None:
            reference = series.copy()
        rmse = np.sqrt(np.mean((series-target)[mask]**2))
        delta = np.sqrt(np.mean((series-reference)[mask]**2))
        print(f"{candidate.name},{candidate.multiplies},{trace_rms:.5f},{rmse:.5f},{delta:.5f},{mask.sum()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    run(parser.parse_args().archive)

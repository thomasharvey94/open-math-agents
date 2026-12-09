"""Matrix-free benchmarks on GroupLens incidence and a graph of overlapping feature groups."""
import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from time import perf_counter
from zipfile import ZipFile
import numpy as np
from scipy.sparse import coo_matrix,diags,eye
from threadpoolctl import threadpool_limits
from lift import prepare,solve,eigenpair


def movielens(archive):
    if sha256(archive.read_bytes()).hexdigest()!="50d2a982c66986937beb9ffb3aa76efe955bf3d5c6b761f4e3a7cd717c6a3229":
        raise ValueError("expected the original MovieLens 100K archive")
    with ZipFile(archive) as z:
        triples=np.loadtxt(BytesIO(z.read("ml-100k/u.data")),dtype=int,usecols=(0,1,2))
        catalogue=[r.split("|") for r in z.read("ml-100k/u.item").decode("latin1").splitlines()]
    good=triples[triples[:,2]>=4]
    n,m=triples[:,0].max(),triples[:,1].max()
    S=coo_matrix((np.ones(len(good)),(good[:,0]-1,good[:,1]-1)),shape=(n,m)).tocsr()
    popularity=np.asarray(S.sum(axis=0)).ravel()
    present=popularity>0
    retained=np.flatnonzero(present)
    S=S[np.diff(S.indptr)>0]
    S=S[:,retained]@diags(1/popularity[retained])
    # One unit of feature mass per film and a chronological chain in each genre.
    links={}
    for genre in range(19):
        members=[(r[2][-4:],int(r[0])-1) for r in catalogue
                 if r[5+genre]=="1" and present[int(r[0])-1]]
        members.sort()
        for (_,a),(_,b) in zip(members,members[1:]):
            key=tuple(sorted((a,b)))
            links[key]=links.get(key,0)+1
    a,b=map(np.asarray,zip(*links))
    values=np.asarray(list(links.values()),dtype=float)
    adjacency=coo_matrix((np.r_[values,values],(np.r_[a,b],np.r_[b,a])),shape=(m,m)).tocsr()
    B=(eye(m,format="csr")+adjacency)[retained][:,retained]
    return S,B


def chain(groups=180,members=100):
    # Each feature is a dense clique in the expanded affinity, coupled to its neighbors.
    n=groups*members
    S=coo_matrix((np.ones(n),(np.arange(n),np.repeat(np.arange(groups),members))),
                 shape=(n,groups)).tocsr()
    weights=1+np.arange(groups-1)%7
    B=diags([weights,np.full(groups,2.),weights],[-1,0,1],format="csr")
    return S,B


def run(name,S,B,shift,do_eigen):
    system=prepare(S,B,shift)
    print(name, "vertices",system.size,"features",system.auxiliary,"nonzeros S/B/lift/LU",
          S.nnz,B.nnz,system.lift_entries,system.factor_entries,
          "shift",f"{system.shift:.4g}","setup sec",f"{system.factor_seconds:.3f}",flush=True)
    rng=np.random.default_rng(143288)
    rhs=[rng.normal(size=system.size) for _ in range(8)]
    for kind in ("none","degree","lift"):
        start=perf_counter()
        runs=[solve(system,b,kind) for b in rhs]
        print(kind,"total CG iterations",sum(r[1] for r in runs),"maximum relative residual",
              f"{max(r[2] for r in runs):.2g}","eight solve seconds",f"{perf_counter()-start:.3f}",flush=True)
        if do_eigen:
            start=perf_counter()
            lam,res,outer,inner=eigenpair(system,kind)
            print(kind,"Fiedler",f"{lam:.9g}","residual",f"{res:.2g}",
                  "inverse applications",outer,"total inner CG",inner,
                  "eigensolve seconds",f"{perf_counter()-start:.3f}",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive",type=Path)
    a=p.parse_args()
    with threadpool_limits(limits=1):
        run("MovieLens 100K",*movielens(a.archive),.005,True)
        run("synthetic feature chain",*chain(),.0001,False)

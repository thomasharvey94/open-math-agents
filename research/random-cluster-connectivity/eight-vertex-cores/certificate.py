"""Integer certificate for two connectivity events in random-cluster networks.

Run with Python 3 and NumPy. The optional argument is a maximum core order
from 2 through 8; default 8. Arrays encode partitions and integer coefficients.
"""
from itertools import combinations, permutations
from math import comb, factorial
from time import monotonic
import numpy as np


def partition_tables(n,edges):
    # A label is the least vertex of its component. Adding one edge merges
    # its endpoint classes. All subgraph states reduce to these partitions.
    labels=[tuple(range(n))]
    loc={labels[0]:0}
    transitions=[]
    for part in labels:
        moves=[]
        for i,j in edges:
            a,b=sorted((part[i],part[j]))
            merged=tuple(a if v==b else v for v in part)
            if merged not in loc:
                loc[merged]=len(labels)
                labels.append(merged)
            moves.append(loc[merged])
        transitions.append(moves)
    assert len(labels)<1<<16
    trans=np.array(transitions,dtype=np.uint16)
    mask_part=np.empty(1<<len(edges),dtype=np.uint16)
    mask_part[0]=0
    for i in range(len(edges)):
        t=1<<i
        # Bound temporary memory even for the last bit of the 28-edge mask.
        for start in range(0,t,1<<20):
            stop=min(start+(1<<20),t)
            mask_part[t+start:t+stop]=trans[mask_part[start:stop],i]
    flags=np.array([[p[i]==p[j] for i,j in edges] for p in labels],dtype=np.int32)
    parts=np.array([len(set(p)) for p in labels],dtype=np.int32)
    return mask_part,flags,parts


def permutation_blocks(n,edges,chunk=7):
    edge_id={e:i for i,e in enumerate(edges)}
    perms=list(permutations(range(n)))
    actions=np.array([[1<<edge_id[tuple(sorted((p[i],p[j])))] for i,j in edges] for p in perms],dtype=np.uint32)
    tables=[]
    for begin in range(0,len(edges),chunk):
        count=min(chunk,len(edges)-begin)
        tab=np.empty((1<<count,len(perms)),dtype=np.uint32)
        tab[0]=0
        for j in range(count):
            t=1<<j
            tab[t:2*t]=tab[:t] | actions[:,begin+j]
        tables.append(tab)
    return tables


def representatives(n,edges):
    tables=permutation_blocks(n,edges)
    full=1<<len(edges)
    seen=np.zeros(full,dtype=bool)
    block=1<<16
    for start in range(0,full,block):
        missing=np.flatnonzero(~seen[start:start+block])
        for offset in missing:
            word=start+int(offset)
            if seen[word]:continue
            base=word
            orbit=np.zeros(factorial(n),dtype=np.uint32)
            for tab in tables:
                orbit |= tab[base%len(tab)]
                base//=len(tab)
            assert base==0
            seen[orbit]=True
            yield word
    assert seen.all()


def submasks(word):
    """Masks with arbitrary values on the set bits, zero elsewhere."""
    out=np.empty(1<<word.bit_count(),dtype=np.uint32)
    out[0]=0;t=1
    while word:
        bit=word&-word
        out[t:2*t]=out[:t]|bit
        t*=2;word^=bit
    return out


def certify(n,verbose=True):
    edges=list(combinations(range(n),2))
    mask_part,flags,components=partition_tables(n,edges)
    # poly[h,m] gives coefficient of t**m in (1+t)**h.
    poly=np.array([[comb(h,m) for m in range(2*n+1)] for h in range(2*n+1)],dtype=np.int64)
    # Every colour split contributes at most one to an entry with either sign.
    # The binomial reweighting is bounded by 2^(2n). Fixed-width linear
    # algebra below is therefore exact for every checked n.
    assert 2**len(edges)<2**31
    assert (2**len(edges))*(2**(2*n))<2**63
    reps=0
    nonzeros=0
    pairs=0
    num_part=len(components)
    histogram = np.zeros(num_part*num_part,dtype=np.int32)
    for word in representatives(n,edges):
        small=word
        while small.bit_count()>17:
            small ^= 1<<(small.bit_length()-1)
        lo=submasks(small)
        high=submasks(word^small)
        touched=[]
        for hi in high:
            idx=hi|lo
            a=mask_part[idx]
            b=mask_part[word^idx]
            # Swapping red and blue gives the same outer product. Equal
            # partitions contribute zero, and a<b chooses one orientation.
            valid=a<b
            a=a[valid].astype(np.int32);b=b[valid].astype(np.int32)
            here,num=np.unique(a*num_part+b,return_counts=True)
            touched.append(here[histogram[here]==0])
            histogram[here]+=num.astype(np.int32)
        keys=np.concatenate(touched)
        cnt=histogram[keys].astype(np.int64)
        histogram[keys]=0
        a=keys//num_part;b=keys%num_part
        D=flags[a]-flags[b]
        rank=2*n-components[a]-components[b]
        raw=np.zeros((2*n+1,len(edges),len(edges)),dtype=np.int64)
        for h in np.unique(rank):
            take=rank==h
            E=D[take].astype(np.int64)
            raw[h]=E.T@(cnt[take,None]*E)
        if n<=7:
            # For these orders even the raw q-coefficients have no negative sign.
            assert np.all(raw>=0)
        coefs=poly.T@raw.reshape(2*n+1,-1)
        if np.any(coefs<0):
            m,z=np.argwhere(coefs<0)[0]
            i,j=divmod(int(z),len(edges))
            raise AssertionError((word,edges[i],edges[j],m,coefs[m,z]))
        reps+=1
        nonzeros+=np.count_nonzero(coefs)
        pairs+=len(keys)
    if verbose: print('n, unlabelled simple graphs, nonzero nonnegative coefficients, partition pairs:',n,reps,nonzeros,pairs,flush=True)
    return reps,nonzeros

if __name__=='__main__':
    import sys
    start=monotonic()
    if not __debug__:
        raise RuntimeError("Enable assertions to verify the certificate.")
    n=int(sys.argv[1]) if len(sys.argv)>1 else 8
    assert 2<=n<=8
    counts={2:(2,2),3:(4,59),4:(11,1027),5:(34,14001),6:(156,220081),
            7:(1044,4139616),8:(12346,116309180)}
    for k in range(2,n+1):
        assert certify(k)==counts[k]
    print('seconds:',monotonic()-start)

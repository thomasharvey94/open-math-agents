"""Certified causal lower bounds for a finite, zero-field, binary Ising grid.
Use only integer edge weights, fractions, and explicitly rounded entropy values.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import prod
from time import perf_counter

SCALE = 1 << 44


@lru_cache(None)
def ln_unit(x):
    """Rational bounds on ln(x) for 1 <= x <= 2 using the atanh series."""
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    terms=20
    s=2*sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    err=2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return s,s+err


@lru_cache(None)
def log2_positive(x):
    x=F(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/F(2)**k
    if y<1:
        y*=2
        k-=1
    lo,hi=ln_unit(y)
    l2,u2=ln_unit(F(2))
    return k+lo/u2,k+hi/l2


@lru_cache(None)
def entropy(p):
    lo=hi=F(0)
    for x in (p,1-p):
        if x:
            a,b=log2_positive(1/x)
            lo+=x*a
            hi+=x*b
    return lo,hi


@lru_cache(None)
def reward_band(p, crossover):
    if crossover is None:
        lo,hi=entropy(p)
    else:
        assert 0<=crossover<=F(1,2)
        z=crossover+(1-2*crossover)*p
        out_lo,out_hi=entropy(z)
        noise_lo,noise_hi=entropy(crossover)
        lo,hi=out_lo-noise_hi,out_hi-noise_lo
    return max(0,lo*SCALE//1),-(-hi*SCALE//1)


def reward(p,crossover):
    return reward_band(p,crossover)[0]


def grid(rows,cols,ratio=2,frustrated=False):
    """Return integer factors (agree,disagree); vertical bonds alternate by column."""
    edges=[]
    for i in range(rows*cols):
        y,x=divmod(i,cols)
        if x+1<cols:
            edges.append((i,i+1,ratio,1))
        if y+1<rows:
            edges.append((i,i+cols,1,ratio) if frustrated and x%2 else (i,i+cols,ratio,1))
    return edges


def stripe_order(rows,cols,edges,width):
    """Relabel a grid so a fixed memory retains the previous row inside each stripe."""
    if width<1: raise ValueError("stripe width must be positive")
    order=[row*cols+col for start in range(0,cols,width) for row in range(rows)
           for col in range(start,min(start+width,cols))]
    loc={old:new for new,old in enumerate(order)}
    return sorted((min(loc[a],loc[b]),max(loc[a],loc[b]),w,d) for a,b,w,d in edges)


@lru_cache(None)
def enumerate_patch(core_size,bound_size,edge_specs):
    """Return P(target=1|boundary) for all boundary assignments, exactly."""
    probs=[]
    for b in range(1<<bound_size):
        partition=[0,0]
        for c in range(1<<core_size):
            spin=c|(b<<core_size)
            weight=prod(a if ((spin>>i)^(spin>>j))&1==0 else d for i,j,a,d in edge_specs)
            partition[c&1]+=weight
        probs.append(F(partition[1],sum(partition)))
    return tuple(probs)


def adjacency(n,edges):
    graph=[{} for _ in range(n)]
    for a,b,agree,disagree in edges:
        if not (0<=a<b<n and agree>0 and disagree>0) or b in graph[a]:
            raise ValueError("expected distinct ordered vertices and positive factors")
        graph[a][b]=graph[b][a]=(agree,disagree)
    return graph


def patch_table(graph,i,rad,memory):
    core={i}
    for _ in range(rad):
        core |= {v for u in core for v in graph[u] if v>=i}
    core=[i]+sorted(core-{i})
    boundary=sorted({v for u in core for v in graph[u] if v not in core})
    nodes=core+boundary
    ix={u:j for j,u in enumerate(nodes)}
    touching=sorted({(min(u,v),max(u,v)) for u in core for v in graph[u]})
    specs=tuple((ix[a],ix[b],*graph[a][b]) for a,b in touching)
    probs=enumerate_patch(len(core),len(boundary),specs)
    # Previous physical bits are stored relative to the anchor at vertex 0, fixed to one.
    pinned=tuple((t,i-1-j) for t,j in enumerate(boundary) if j and 0<=i-1-j<memory)
    anchor=boundary.index(0) if 0 in boundary else None
    grouped={}
    for b,p in enumerate(probs):
        if anchor is not None and (b>>anchor)&1==0:
            continue
        key=sum(((b>>t)&1)<<k for t,k in pinned)
        if key in grouped:
            l,u=grouped[key]
            grouped[key]=(min(l,p),max(u,p))
        else:
            grouped[key]=(p,p)
    mask=sum(1<<k for _,k in pinned)
    return mask,grouped


def causal_bounds(rows,cols,edges,radius=1,memory=2,crossover=None,policy=None):
    """Bound the least causal score. A supplied dictionary receives certified optimum endpoints."""
    n=rows*cols
    if n<1 or memory<0 or radius<0: raise ValueError("empty grid or negative radius/memory")
    graph=adjacency(n,edges)
    states=1<<memory
    v=[(0,0,0)]*states
    cheap=reward(F(1,2),crossover)
    for i in reversed(range(1,n)):
        identities={}
        mask,groups=patch_table(graph,i,radius,memory)
        nxt=[]
        cheap+=min(reward(p,crossover) for lu in groups.values() for p in lu)
        for s in range(states):
            lo,hi=groups[s&mask]
            vn=v[(s<<1)&(states-1)]
            vp=v[((s<<1)|1)&(states-1)]
            def cost(p):
                a,d=p.numerator,p.denominator
                r0,r1=reward_band(p,crossover)
                low=r0+((d-a)*vn[0]+a*vp[0])//d
                high=r1-(-((d-a)*vn[1]+a*vp[1])//d)
                # Both rewards are invariant under a simultaneous swap of the two branches.
                key=min((p,vn[2],vp[2]),(1-p,vp[2],vn[2]))
                ident=identities.setdefault(key,len(identities)+1)
                return low,high,ident
            left,right=cost(lo),cost(hi)
            if left[1]<=right[0] or left[2]==right[2]:
                choice,chosen=lo,left
            elif right[1]<=left[0]:
                choice,chosen=hi,right
            else:
                if policy is not None:
                    raise ArithmeticError("Increase SCALE or log precision to certify an endpoint")
                key=("min",*sorted((left[2],right[2])))
                chosen=(min(left[0],right[0]),min(left[1],right[1]),
                        identities.setdefault(key,len(identities)+1))
            if policy is not None: policy[i,s]=choice
            nxt.append(chosen)
        v=nxt
    return F(reward(F(1,2),crossover)+v[1&(states-1)][0],SCALE),F(cheap,SCALE)


def sample_policy(n,memory,policy,randrange):
    """Sample exactly from the certified rational causal policy with a global fair sign."""
    anchor=randrange(2)
    s=1&((1<<memory)-1)
    result=[anchor]
    for i in range(1,n):
        p=policy[i,s]
        bit=int(randrange(p.denominator)<p.numerator)
        result.append(bit if anchor else 1-bit)
        s=((s<<1)|bit)&((1<<memory)-1)
    return result


def entropy_of_weights(weights):
    """Outward Shannon-entropy enclosure for positive unnormalized integer weights."""
    z=sum(weights)
    l,u=log2_positive(F(z))
    for w,num in Counter(weights).items():
        lo,hi=log2_positive(F(w))
        l-=F(num*w,z)*hi
        u-=F(num*w,z)*lo
    return l,u


def exact_checks(rows,cols,edges,radius,memory,crossover):
    """Compare all actual prefix probabilities and the full channel output law."""
    n=rows*cols
    graph=adjacency(n,edges)
    weights=[prod(a if ((spin>>i)^(spin>>j))&1==0 else b for i,j,a,b in edges)
             for spin in range(1<<n)]
    assert all(w==weights[-i-1] for i,w in enumerate(weights))
    for i in range(1,n):
        mask,groups=patch_table(graph,i,radius,memory)
        totals=Counter()
        for spin,w in enumerate(weights):
            totals[spin% (1<<(i+1))]+=w
        for prefix in range(1,1<<i,2):
            mem=sum(((prefix>>(i-1-j))&1)<<j for j in range(min(memory,i)))
            lo,hi=groups[mem&mask]
            a,b=totals[prefix],totals[prefix+(1<<i)]
            assert lo<=F(b,a+b)<=hi
    target=entropy_of_weights(weights)
    y=weights.copy()
    a,b=crossover.numerator,crossover.denominator
    for j in range(n):
        v=1<<j
        for k in range(1<<n):
            if k&v: continue
            i0,i1=y[k],y[k+v]
            y[k]=(b-a)*i0+a*i1
            y[k+v]=a*i0+(b-a)*i1
    assert sum(y)==sum(weights)*b**n
    out_lo,out_hi=entropy_of_weights(y)
    e_lo,e_hi=entropy(crossover)
    return target,(out_lo-n*e_hi,out_hi-n*e_lo)


def decimal_floor(q,digits=6):
    return f"{(q*10**digits)//1//10**digits}.{(q*10**digits)//1%10**digits:0{digits}d}"


def main():
    assert causal_bounds(1,1,[])[0]==1
    assert causal_bounds(2,2,grid(2,2,1),crossover=F(1,2))[0]==0
    flat,_=causal_bounds(2,2,grid(2,2,1))
    assert flat==4
    full,_=causal_bounds(2,2,grid(2,2),4,4,policy={})
    exact,_=exact_checks(2,2,grid(2,2),4,4,F(1,10))
    assert full<=exact[0] and exact[1]-full < F(1,10**10)
    for rows,cols in ((3,3),(5,6)):
        for fr in (False,True):
            for strength in (2,4):
                start=perf_counter()
                e=grid(rows,cols,strength,fr)
                policy={}
                L,cheap=causal_bounds(rows,cols,e,1,cols,policy=policy)
                assert len(policy)==(rows*cols-1)*(1<<cols)
                MI,_=causal_bounds(rows,cols,e,1,cols,F(1,10),{})
                # |beta J|/ln(2) is 1/2 or 1 per edge for these factors.
                old=max(0,F(rows*cols)-F(len(e))*(1 if strength==4 else F(1,2)))
                row=[rows,cols,fr,strength,*(decimal_floor(x) for x in (old,cheap,L,MI))]
                if rows==3:
                    for certified,(low,hi) in zip((L,MI),exact_checks(rows,cols,e,1,cols,F(1,10))):
                        assert certified<=low and hi-low<F(1,10**14)
                        assert decimal_floor(low)==decimal_floor(hi)
                        row.append(decimal_floor(low))
                assert L>=cheap-F(rows*cols,SCALE)
                print(*row,round(perf_counter()-start,3),flush=True)
    edges=grid(32,32,4,True)
    for name,ee in (("row",edges),("stripes",stripe_order(32,32,edges,4))):
        values=[causal_bounds(32,32,ee,1,4,channel,policy={})[0] for channel in (None,F(1,10))]
        print("32 x 32",name,*(decimal_floor(q) for q in values))


if __name__=="__main__":
    main()

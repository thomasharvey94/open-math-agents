"""Piecewise-linear truck-load potential, with exact integer certificate replay."""
import argparse
from bisect import bisect_right
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import instances
from route_lower import _requirement


def load_interval(i,j,net,depot,cap):
    # Consecutive service stops only. The initial and final depot loads are zero.
    lo = int(net[i]>0 or net[j]<0)
    hi = cap-int(net[i]<0 or net[j]>0)
    if i==depot or j==depot:
        hi=0
    return lo,hi


def structure(net,depot,cap,cuts):
    n = len(net)
    memberships = [set(c) for c in cuts]
    assert all(c and depot not in c and all(0<=i<n for i in c) for c in memberships)
    demands = [_requirement(net,cap,c) for c in memberships]
    visits = [(abs(q)+cap-1)//cap for q in net]
    return memberships,demands,visits


def vertex_prices(net,depot,cap,dist,cert):
    s = cert['scale']
    F = cert['state']
    W,Z = cert.get('quantity',[0]*len(net)),cert.get('visit',[0]*len(net))
    partitions = cert.get('lots')
    cuts = [e[0] for e in cert['cuts']]
    yc = [e[1] for e in cert['cuts']]
    n = len(net)
    if (type(s) is not int or s<1 or len(F)!=n or len(W)!=n or len(Z)!=n or
            any(len(row)!=cap+1 for row in F) or min(Z+yc)<0):
        raise ValueError("invalid certificate dimensions or signs")
    if not all(type(x) is int for x in W+Z+yc+[x for row in F for x in row]):
        raise ValueError("certificate requires integer numerators")
    sets,requirements,visits = structure(net,depot,cap,cuts)
    demand = sum(q*w for q,w in zip(net,W))+sum(x*z for x,z in zip(visits,Z))
    if partitions is not None:
        if 'quantity' in cert or 'visit' in cert or len(partitions)!=n:
            raise ValueError("inconsistent station pricing mode")
        for b,prices in zip(net,partitions):
            if len(prices)!=min(cap,abs(b)) or any(type(v) is not int for v in prices):
                raise ValueError("invalid station lot prices")
            least=[0]
            for t in range(1,abs(b)+1):
                least.append(min(least[t-q]+prices[q-1] for q in range(1,min(cap,t)+1)))
            demand+=least[-1]
    demand += sum(r*p for r,p in zip(requirements,yc))
    # The smallest common denominator that makes every inequality true.
    denominator = s
    for i in range(n):
        for j in range(n):
            if i==j:
                continue
            low,high = load_interval(i,j,net,depot,cap)
            if low>high:
                continue
            charge = sum(p for c,p in zip(sets,yc) if i in c and j not in c)
            lhs = max(F[i][l]-F[j][l] for l in range(low,high+1))+charge
            price = dist[i][j]
            if price==0:
                if lhs>0:
                    raise ValueError("positive price on a zero-cost move")
            else:
                denominator=max(denominator,(lhs+price-1)//price)
        sign=1 if net[i]>0 else -1
        for l in range(cap+1):
            for amount in range(1,min(abs(net[i]),cap-l if sign>0 else l)+1):
                q=sign*amount
                reward = W[i]*q+Z[i] if partitions is None else partitions[i][amount-1]
                lhs=F[i][l]-F[i][l+q]+reward
                denominator=max(denominator,(lhs+499)//500)
    return denominator,demand


def verify(net,depot,cap,dist,cert):
    s,num = vertex_prices(net,depot,cap,dist,cert)
    if s!=cert['scale'] or num!=cert['numerator']:
        raise ValueError("infeasible or inconsistent load-state witness")
    return (num+s-1)//s


def optimize(net,depot,cap,dist,cuts,partition=False,return_traffic=False):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    sets,requirements,visits = structure(net,depot,cap,cuts)
    n = len(net)
    knots = sorted(set([0,1,cap-1,cap]+[round(cap*j/6) for j in range(1,6)]))
    width = len(knots)
    nw = n*width
    lot_idx,progress_idx=[],[]
    nz=nw+2*n
    if partition:
        nz=nw
        for q in net:
            m=min(cap,abs(q))
            lot_idx.append(list(range(nz,nz+m)))
            nz+=m
            progress_idx.append(list(range(nz,nz+abs(q)+1)))
            nz+=abs(q)+1
    size = nz+len(cuts)
    interpolation = []
    for l in range(cap+1):
        j = min(bisect_right(knots,l)-1,width-2)
        t = (l-knots[j])/(knots[j+1]-knots[j])
        interpolation.append([(k,v) for k,v in ((j,1-t),(j+1,t)) if v])
    obj=np.zeros(size)
    obj[nz:] = requirements
    bounds=[(None,None)]*nz+[(0,None)]*len(cuts)
    if partition:
        for p in progress_idx:
            bounds[p[0]]=(0,0)
            obj[p[-1]]=1
    else:
        obj[nw:nz]=[*net,*visits]
        bounds[nw+n:nz]=[(0,None)]*n
        bounds[nw+depot]=bounds[nw+n+depot]=(0,0)
    for j in range(width):
        bounds[depot*width+j] = (0,0)
    service = []
    for i in range(n):
        if partition:
            for t in range(1,abs(net[i])+1):
                for q in range(1,min(t,cap)+1):
                    service.append(([(progress_idx[i][t],1),(progress_idx[i][t-q],-1),
                                     (lot_idx[i][q-1],-1)],0))
        sign=1 if net[i]>0 else -1
        for l in range(cap+1):
            for v in range(1,min(abs(net[i]),cap-l if sign>0 else l)+1):
                q=sign*v
                items=[(i*width+k,w) for k,w in interpolation[l]]
                items += [(i*width+k,-w) for k,w in interpolation[l+q]]
                reward=[(lot_idx[i][v-1],1)] if partition else [(nw+i,q),(nw+n+i,1)]
                service.append((items+reward,500))
    all_pairs = [(i,j) for i in range(n) for j in range(n) if i!=j]
    exits = {(i,j):[k for k,S in enumerate(sets) if i in S and j not in S] for i,j in all_pairs}
    active = set()
    for i in range(n):
        for j in sorted(range(n),key=lambda j:dist[i][j])[:9]+[depot]:
            if i!=j:
                active.update(((i,j),(j,i)))
    best=None
    for iteration in range(12):
        rows,cols,weights,rhs=[],[],[],[]
        def add(terms,cost):
            row=len(rhs)
            rhs.append(cost)
            for col,value in terms:
                rows.append(row);cols.append(col);weights.append(value)
        for terms,cost in service:
            add(terms,cost)
        traffic_rows=[]
        for i,j in sorted(active):
            lo,hi=load_interval(i,j,net,depot,cap)
            if lo>hi:
                continue
            for l in sorted({lo,hi,*[k for k in knots if lo<k<hi]}):
                terms=[(i*width+k,v) for k,v in interpolation[l]]
                terms += [(j*width+k,-v) for k,v in interpolation[l]]
                traffic_rows.append((len(rhs),i,j))
                add(terms+[(nz+c,1) for c in exits[i,j]],dist[i][j])
        mat=coo_matrix((weights,(rows,cols)),shape=(len(rhs),size)).tocsr()
        res=linprog(-obj,A_ub=mat,b_ub=rhs,bounds=bounds,method='highs')
        if not res.success:
            raise ValueError(res.message)
        v=res.x
        grid=v[:nw].reshape(n,width)
        F=np.stack([np.interp(np.arange(cap+1),knots,row) for row in grid])
        Y=v[nz:]
        scale=1000000
        cert=dict(scale=scale,state=np.rint(scale*F).astype('int64').tolist(),
                  cuts=[[sorted(S),round(y*scale)] for S,y in zip(sets,Y) if round(y*scale)>0])
        if partition:
            cert['lots']=[[round(v[k]*scale) for k in price] for price in lot_idx]
        else:
            cert['quantity']=np.rint(v[nw:nw+n]*scale).astype('int64').tolist()
            cert['visit']=np.maximum(0,np.rint(scale*v[nw+n:nz])).astype('int64').tolist()
        den,num=vertex_prices(net,depot,cap,dist,cert)
        cert.update(scale=den,numerator=num)
        val=verify(net,depot,cap,dist,cert)
        if best is None or val>best[0]:
            best=val,cert
        violations=[]
        for i,j in all_pairs:
            if (i,j) in active:
                continue
            lo,hi=load_interval(i,j,net,depot,cap)
            if lo>hi:
                continue
            excess=max(F[i,lo:hi+1]-F[j,lo:hi+1])+sum(Y[k] for k in exits[i,j])-dist[i][j]
            if excess>1e-6:
                violations.append((excess,i,j))
        if not violations:
            break
        active.update((i,j) for _,i,j in sorted(violations,reverse=True)[:max(100,n*2)])
    if return_traffic:
        traffic=np.zeros((n,n))
        for row,i,j in traffic_rows:
            traffic[i,j]+=max(0.,-res.ineqlin.marginals[row])
        return *best,traffic
    return best


def separate(net,depot,cap,xy,dist,cuts,rounds):
    """Use travel marginals to propose additional cuts, then recheck exactly."""
    import networkx as nx
    import numpy as np
    from route_lower import _candidate_masks
    n=len(net)
    universe=set(range(n))
    masks=_candidate_masks(tuple(map(tuple,xy)),depot,tuple(map(tuple,dist)))
    candidates={tuple(i for i in range(n) if m>>i&1) for m in masks}
    selected=set(map(tuple,cuts))
    winner=None
    for it in range(rounds+1):
        val,cert,traffic=optimize(net,depot,cap,dist,sorted(selected),True,True)
        if winner is None or val>winner[0]:
            winner=val,cert
        if it==rounds:
            break
        undirected=nx.Graph()
        undirected.add_nodes_from(range(n))
        for i in range(n):
            for j in range(i+1,n):
                f=(traffic[i,j]+traffic[j,i])/2
                if f>1e-9 or j==depot or i==depot:
                    undirected.add_edge(i,j,capacity=max(f,1e-10))
        tree=nx.gomory_hu_tree(undirected,capacity='capacity')
        edges=list(tree.edges(data=True))
        for i,j,attr in edges:
            tree.remove_edge(i,j)
            side=nx.node_connected_component(tree,i)
            side=universe-side if depot in side else side
            if side:
                candidates.add(tuple(sorted(side)))
            tree.add_edge(i,j,**attr)
        best=[]
        for s in candidates-selected:
            side=list(s)
            outside=list(universe-set(side))
            demand=_requirement(net,cap,side)
            violation=demand-float(traffic[np.ix_(side,outside)].sum())
            if violation>1e-5:
                best.append((violation,s))
        if not best:
            break
        selected.update(s for _,s in sorted(best,reverse=True)[:30])
    return winner


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('witness',type=Path)
    p.add_argument('street',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('cases',nargs='+',help='YYYY-MM-DD:capacity')
    p.add_argument('--partition',action='store_true')
    p.add_argument('--separate',type=int,default=0)
    args=p.parse_args()
    from street_metric import load_metric
    requested={tuple(x.split(':')) for x in args.cases}
    results={}
    with ZipFile(args.witness) as base:
        for day,_,xy,net,depot,dist,_ in instances(args.archive,load_metric(args.street)):
            for date,capacity in sorted(requested):
                if day!=date:
                    continue
                cap=int(capacity)
                plan=json.loads(base.read(day+'.json'))['plans'][capacity]
                cuts={tuple(c['stations']) for c in plan['time_dual']['cuts']+plan['cut']['cuts']}
                if args.separate:
                    lower,cert=separate(net,depot,cap,xy,dist,sorted(cuts),args.separate)
                else:
                    lower,cert=optimize(net,depot,cap,dist,sorted(cuts),args.partition)
                seconds25=6*lower+25*60*sum(max(0,q) for q in net)
                results[day+':'+capacity]=cert
                args.output.write_text(json.dumps(results,separators=(',',':'))+'\n',encoding='utf8')
                print(day,cap,seconds25/90000,'hours lower',flush=True)

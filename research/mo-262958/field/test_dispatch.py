"""Compare truck certificates to exhaustive small pickup/delivery instances."""
from functools import lru_cache
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from capacity_routes import audit_route,solve_route
from dispatch_audit import departure_cost
from load_states import optimize,verify
from route_dual import dual_lower_bounds,verify_dual
from route_lower import lower_bounds,verify_certificate


def exact(net,depot,cap,cost,service):
    initial=sum(v for v in net)
    assert initial==0
    @lru_cache(None)
    def go(left,current):
        if not any(left):
            return cost[current][depot]
        load=-sum(left)
        best=None
        for i,v in enumerate(left):
            limit=min(v,cap-load) if v>0 else min(-v,load)
            for qa in range(1,limit+1):
                q=qa if v>0 else -qa
                rest=list(left)
                rest[i]-=q
                candidate=cost[current][i]+service+go(tuple(rest),i)
                if best is None or candidate<best:
                    best=candidate
        assert best is not None
        return best
    return go(tuple(net),depot)


def run():
    rng=Random(262958)
    for repeat in range(12):
        n=4+repeat%3
        cap=2+repeat%4
        xy=[(k*100+rng.randrange(100),rng.randrange(900)) for k in range(n)]
        dist=[[sum(abs(u-v) for u,v in zip(a,b)) for b in xy] for a in xy]
        v=[0]*(n-1)
        for _ in range(n+1):
            i,j=rng.sample(range(n-1),2)
            v[i]+=1
            v[j]-=1
        if not any(v):
            v[0],v[1]=1,-1
        net=v+[0]
        depot=n-1
        opt=exact(net,depot,cap,dist,0)
        shift=exact(net,depot,cap,dist,500)
        lower,cut=lower_bounds(xy,net,depot,cap,dist)
        assert verify_certificate(net,depot,cap,dist,cut)==lower<=opt
        directed=departure_cost(dist,depot)
        dual,cert=dual_lower_bounds(net,depot,cap,directed,cut)
        assert verify_dual(net,depot,cap,directed,cert)==dual<=shift
        groups=[e['stations'] for e in cut['cuts']]
        for partition in (False,True):
            val,witness=optimize(net,depot,cap,dist,groups,partition)
            assert verify(net,depot,cap,dist,witness)==val<=shift
        shortest,fastest=solve_route(net,dist,depot,cap)
        assert shortest[0]==audit_route(shortest[1],net,dist,depot,cap) and shortest[0]>=opt
        assert fastest[0]+500*len(fastest[1])>=shift
    print('12 exact small optima passed for distance, service time and both state pricing modes.')


if __name__=='__main__':
    run()

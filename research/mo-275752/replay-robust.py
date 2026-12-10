"""Exact arithmetic replay of the 100-point marginal grid and the weighted risk bound."""
from collections import Counter
from fractions import Fraction as F

N = 100
ATOMS = 990
successes = [99 + 4*i for i in range(N)]
response = [F(k,ATOMS) for k in successes]


def mask_law(stride):
    # Shifting each response window preserves its exact length. A single common
    # random draw controls every coordinate, so these masks need not be independent.
    counts = Counter(tuple(i for i,k in enumerate(successes) if (t-stride*i)%ATOMS < k)
                     for t in range(ATOMS))
    return {mask:F(count,ATOMS) for mask,count in counts.items()}


def conditional_group_risk(size, observed, correlation):
    # Equicorrelated block with unit variances, independent of the other block.
    missing = size-observed
    raw = missing + missing*(missing-1)*correlation
    if observed == 0: return raw
    return raw - missing**2*observed*correlation**2/(1+(observed-1)*correlation)


def verify():
    # For any set of k respondents, its largest-index marginal is at least
    # response[k-1]. Thus these 100 inequalities certify all possible subsets.
    margins = [response[k-1]-F(k,200) for k in range(1,N+1)]
    assert min(margins)==0 and margins.index(0)==N-1
    assert sum(response)==30
    blocks = [(30,F(2,3)),(70,F(9,10))]
    covariances = [1+(size-1)*rho for size,rho in blocks for _ in range(size)]
    v=sum(covariances)
    bound=5000-(10000-v)**2/20000
    assert bound==v-v*v/20000
    for stride in (0,37):
        law=mask_law(stride); assert sum(law.values())==1
        assert [sum(p for mask,p in law.items() if i in mask) for i in range(N)]==response
        expected_risk=F(0); observed_max=F(0)
        for mask,weight in law.items():
            k1=sum(i<30 for i in mask);k2=len(mask)-k1
            risk=sum(conditional_group_risk(size,k,rho) for (size,rho),k in zip(blocks,(k1,k2)))
            saved=v-risk
            largest=max((covariances[i]**2 for i in mask),default=0)
            assert 0 <= risk <= v and largest <= saved
            observed_max += weight*largest
            expected_risk += weight*risk
        threshold=F(1,200)*sum(x*x for x in covariances)
        assert v*v/20000 <= threshold <= observed_max <= v-expected_risk
        assert expected_risk <= bound
        print(f'stride {stride}, {len(law)} distinct masks; v={v}, upper bound={bound}; '
              f'exact risk in [{int(expected_risk*10**6)}/1000000,'
              f'{int(expected_risk*10**6)+1}/1000000)')


if __name__=='__main__': verify()

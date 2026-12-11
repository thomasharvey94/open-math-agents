"""Select a design from exchangeable link-test counts, with a simultaneous regret bound."""
from fractions import Fraction as F
from math import comb, log, sqrt
from design import read_profiles

BINS=[(k,z) for k in range(11) for z in (0,1)]


def payoff(row,k,z):
    return F(row["present" if z else "absent"][k],comb(10,k))


def select(hist,confidence=.95):
    if set(hist)-set(BINS) or any(not isinstance(v,int) or v<0 for v in hist.values()):
        raise ValueError("Expected nonnegative integer counts for (ordinary up, special up)")
    n=sum(hist.values())
    if n<=0 or not 0<confidence<1:
        raise ValueError("Need at least one trial and confidence strictly between zero and one")
    rows=read_profiles()
    utility=[[payoff(r,k,z) for k,z in BINS] for r in rows]
    rates=[sum(hist.get(b,0)*v for b,v in zip(BINS,row))/n for row in utility]
    chosen=max(range(len(rows)),key=rates.__getitem__)
    # A simultaneous two-sided Hoeffding bound for each of 28 unordered comparisons.
    multiplier=sqrt(log(len(rows)*(len(rows)-1)/(1-confidence))/(2*n))
    bounds=[]
    for j in range(len(rows)):
        differences=[a-b for a,b in zip(utility[j], utility[chosen])]
        radius=float(max(differences)-min(differences))*multiplier
        bounds.append(float(rates[j]-rates[chosen])+radius)
    return chosen+1,rates,max(0.,max(bounds)),max(v for j,v in enumerate(bounds) if j!=chosen)


def example(n):
    """Synthetic deterministic frequencies, rounding a specified two-regime model."""
    regime=[(F(3,4),F(99,100),F(17,20)),(F(1,4),F(1,2),F(4,5))]
    masses={b:sum(w*comb(10,b[0])*p**b[0]*(1-p)**(10-b[0])*(q if b[1] else 1-q)
                  for w,p,q in regime) for b in BINS}
    assert sum(masses.values())==1
    counts={b:int(n*m) for b,m in masses.items()}
    for b in sorted(BINS,key=lambda b:n*masses[b]-counts[b],reverse=True)[:n-sum(counts.values())]:
        counts[b]+=1
    return counts


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",nargs="?",type=Path,help="JSON list of [ordinary up, special up, count]")
    args=parser.parse_args()
    if args.file:
        counts={}
        for k,z,n in json.loads(args.file.read_text()):
            if (k,z) in counts:
                raise ValueError("A test bin was repeated")
            counts[k,z]=n
        datasets=[counts]
    else:
        datasets=[example(n) for n in [500,5000,50000,500000]]
    for hist in datasets:
        idx,rates,regret,competitor=select(hist)
        print(sum(hist.values()),"tests; profile",idx,"estimated connectivity",float(rates[idx-1]),
              "95% worst-case regret bound",regret,"best rival advantage upper",competitor)

"""Independent recurrence checks and tests of the interior asymptotic."""
from math import comb, exp, log, pi, sqrt

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def exact(n, k):
    total = int(k == 0)
    for j in range(1, (n+1)//2+1):
        q = k-2*j
        total += choose(q-1,j-1)*choose(n-q,j) if 1 <= q <= n else 0
        q += 1
        total += choose(q-1,j-1)*choose(n-q,j-1) if 1 <= q <= n else 0
    return total

def parameters(r):
    d = sqrt((1-r)**2+4*r**3)
    dp = (2*r-2+12*r*r)/(2*d)
    dpp = (2+24*r)/(2*d)-dp*dp/d
    lam = (1+r+d)/2
    mu = (1+r-d)/2
    slope = r*(1+dp)/(2*lam)
    variance = slope+r*r*dpp/(2*lam)-slope*slope
    return lam,(1+r*r-mu)/d,slope,variance

def ratio(n,k):
    low,high = 0.0,1.0
    while parameters(high)[2] <= k/n:
        high *= 2
    for _ in range(75):
        r=(low+high)/2
        if parameters(r)[2]<k/n:
            low=r
        else:
            high=r
    r=(low+high)/2
    lam,c,_,v=parameters(r)
    approx_log=log(c)+n*log(lam)-k*log(r)-0.5*log(2*pi*n*v)
    return exp(log(exact(n,k))-approx_log)

if __name__=="__main__":
    rows=[[1],[1,0,1]]
    for n in range(2, 55):
        cur=[0]*(2*n+1)
        for i,v in enumerate(rows[-1]):
            cur[i]+=v
            cur[i+1]+=v
        for i,v in enumerate(rows[-2]):
            cur[i+1]-=v
            cur[i+3]+=v
        rows.append(cur)
    for n,row in enumerate(rows):
        assert all(c==exact(n,k) for k,c in enumerate(row))
        assert sum(row)==2**n
    print("Exact recurrence and all row sums agree up to n=54.")
    for numerator,denominator in [(1,4),(1,1),(7,5)]:
        print(numerator,denominator,[round(ratio(n,n*numerator//denominator),7) for n in (100,400,1600)])

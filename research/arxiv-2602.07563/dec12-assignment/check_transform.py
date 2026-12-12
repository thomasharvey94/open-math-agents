"""Independent exact tests of the transformed assignment recurrence, using SymPy."""
from math import comb
from sympy import QQ_I as Q

def coeff_transform(k, m, n, s):
    assert 1 <= k <= min(m,n) and s.x*s.x+s.y*s.y < 1
    z = s*(m*n)/k
    row, u, product = [Q(1)], [Q(1)], Q(1)
    for i in range(1, k+1):
        # Direct division-free equation (41), solved one entry at a time.
        prev, old = row, u
        row = []
        d = n-k+i
        for j in range(i+1):
            if j == i:
                row.append(prev[j-1]+z*row[j-1]/d)
                continue
            num = d*prev[j]
            if j:
                num += (m-j)*((i-j+1)*z*row[j-1] + d*prev[j-1])
            row.append(num/(Q((m-j)*d) - (i-j)*z))
        q = i*z/(m*d)
        product *= 1-q
        v = [entry*(m**(i-j))*product for j,entry in enumerate(row)]
        u = [sum((-1)**(r-j)*comb(i-j,r-j)*v[j] for j in range(r+1)) for r in range(i+1)]
        assert u[0]==Q(1) and sum(u)==row[i]*product
        old = old + [Q(0)]
        f = [u[0]]+[u[r]-(q*(i-r+1)*u[r-1]/i+(1-q)*old[r-1]) for r in range(1,i+1)]
        for r in range(1,i+1):
            assert m*((1-q+q*r/i)*u[r]-(1-q)*old[r]) == r*f[r]+(i-r+1)*f[r-1]
        if m >= 8*k**3:
            # |Re|+|Im| upper-bounds each complex norm with rational data.
            assert sum((abs(x.x)+abs(x.y))*Q(k**r).x/(i**r)
                       for r,x in enumerate(u) if r) < Q(i).x/k
    return k*(k+1)//2

if __name__ == '__main__':
    cases=equations=0
    for k in [1,2,3,4,5,6,8,11,15,20]:
        for m,n in [(k,k),(k+1,2*k),(8*k**3,k),(8*k**3+17,10*k**3+1)]:
            for s in [Q(0),Q(999,1)/1000,Q(-1,999)/1000,Q(-8,5)/10,Q(3,4)/6]:
                equations += coeff_transform(k,m,n,s)
                cases += 1
    print(f'Checked {cases} exact rational-complex test cases, {equations} transformed equations.')

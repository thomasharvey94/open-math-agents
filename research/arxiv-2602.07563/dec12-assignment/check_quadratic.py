"""Exact coefficient and transition checks for quadratic.md, using SymPy."""
from math import comb, factorial
from sympy import QQ_I as Q
from fractions import Fraction as R

def alpha(i,j,m):
    return R(1,factorial(i-j)*factorial(m-j-1)*pow(m*(m-i),j))

def A(j,h,m):
    return R(pow(m-h,j-h),factorial(j-h)) if j>=h else R(0)

def B(r,j,m):
    if j > r:
        return R(0)
    return R(pow(r-m,r-j)*(m-j), (m-r)*factorial(r-j))

def c(i,r,m):
    return alpha(i,i,m)*A(i,r,m)

def transition(i,r,h,m):
    if r<h or r==i:
        return R(0)
    a=m-i
    b=R(a,a+1)
    scale=b**(1-i+h)
    if r==h:
        return scale
    d=r-h
    return (-scale * comb(i-1-h,d) / (a+1) * R(m-r,m-h)**(i-r-1)
            * (R(d,m-h)-R(1,a+1))**(d-1))

def exact_matrix(i,m):
    for r in range(i+1):
        for h in range(i+1):
            assert sum(B(r,j,m)*A(j,h,m) for j in range(h,r+1)) == int(r==h)
    for r in range(i+1):
        for h in range(i):
            z=sum(B(r,j,m)*(R(m,m-j)*alpha(i-1,j,m)*A(j,h,m) if j<i else 0)
                  /alpha(i,j,m) for j in range(h,r+1))
            z+=sum(B(r,j,m)*alpha(i-1,j-1,m)*A(j-1,h,m)/alpha(i,j,m)
                   for j in range(h+1,r+1))
            assert z*c(i,r,m)/c(i-1,h,m)==transition(i,r,h,m), (i,m,r,h)

def exact_solution(k,m,n,s):
    z=s*(m*n)/k
    row=[Q(1)]
    w=[Q(1)]
    product=Q(1)
    for i in range(1,k+1):
        prev,row=row,[]
        d=n-k+i
        for j in range(i):
            num=d*prev[j]
            if j:
                num+=(m-j)*((i-j+1)*z*row[j-1]+d*prev[j-1])
            row.append(num/(Q((m-j)*d)-(i-j)*z))
        row.append(prev[-1]+z*row[-1]/d)
        t=z/(m*d)
        D=1-i*t
        product*=D
        old,w=w,[]
        for r in range(i+1):
            num=sum(Q(transition(i,r,h,m).numerator)/transition(i,r,h,m).denominator*old[h]
                    for h in range(i))
            w.append(D*num/(1-(i-r)*m*t/(m-r)))
        assert sum(w)==product*row[i],(i,k,m,n,s)
        if m>=4*k*k:
            for h in range(i):
                diag=transition(i,h,h,m)
                tail=sum(abs(transition(i,r,h,m)/diag)*R(k,max(i-1,1))**(r-h) for r in range(h+1,i+1))
                assert tail<=R(1,2*k)
    assert row[-1]!=0

if __name__=='__main__':
    num=0
    for i in range(1,12):
        for m in {i+1,i+2,2*i+1,4*i*i}:
            exact_matrix(i,m)
            num+=1
    cases=0
    for k in [1,2,3,5,8,11,17,24]:
        for m,n in [(k+1,k),(2*k+1,k+1),(4*k*k,k),(4*k*k+1,4*k*k)]:
            for s in [Q(0),Q(999,1)/1000,Q(-1,999)/1000,Q(-8,5)/10,Q(3,4)/6]:
                exact_solution(k,m,n,s)
                cases+=1
    print(f'Checked {num} exact transition matrices and {cases} exact Gaussian-rational assignment cases.')

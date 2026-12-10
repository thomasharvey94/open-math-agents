"""Compare both moment updates with explicit summation for all 16 masks."""
from itertools import product
from fractions import Fraction as F
from math import prod
import lower
import upper

w = [495, 627, 759, 891]
p = [F(wi,990) for wi in w]
h, v = [2,11,3,7], [3,1,5,2]
a = [upper.H*5//7, upper.H//3, 2*upper.H, upper.H//2]
B = [[0 if i==j else (i-2*j+3)*upper.H//7 for j in range(4)] for i in range(4)]
K = [[F(0) for j in range(4)] for i in range(4)]
raw = [F(0)]*7
for bits in product((0,1),repeat=4):
    prob=prod(pi if mi else 1-pi for pi,mi in zip(p,bits))
    z=sum(t*m for t,m in zip(h,bits))
    A=sum(t*m for t,m in zip(v,bits))
    for k in range(7):
        raw[k]+=prob*A*A*z**k
    R=[mi-(1-mi)*(F(ai,upper.H)+sum(F(bij,upper.H)*(mj-pj)
           for bij,mj,pj in zip(row,bits,p))) for mi,ai,row in zip(bits,a,B)]
    for i in range(4):
        for j in range(4):
            K[i][j]+=prob*R[i]*R[j]
assert lower.moments(v,h,6,w)==[k*990**4 for k in raw]
assert upper.upper(a,B,w)==sum(abs(x) for row in K for x in row)
print("The lower moment recursion and upper absolute-sum formula agree exactly with all 16 masks.")

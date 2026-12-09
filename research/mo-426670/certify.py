"""Exact rational norm and divergence certificates for the 48-channel crosstalk model."""

from fractions import Fraction as F


def solve(matrix, rhs):
    rows = [list(row)+[val] for row, val in zip(matrix, rhs)]
    for j in range(len(rhs)):
        # Positive definiteness gives positive pivots in this elimination order.
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [v/pivot for v in rows[j]]
        for i in range(len(rhs)):
            if i != j:
                factor = rows[i][j]
                rows[i] = [v-factor*w for v, w in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def main():
    n, r, a = 48, F(7,20), F(18,25)
    g = [1+F(2,25)*(F(4*min(i,n-i),n)-1) for i in range(n)]
    s = [(a**k+a**(n-k))/(1+a**n) for k in range(n)]
    gram = [[r*g[i]*g[j]+(1-r)*s[abs(i-j)] for j in range(n)] for i in range(n)]
    defect = []
    for i in range(n):
        ids = [(i+k) % n for k in (-2,-1,1,2)]
        beta = solve([[gram[j][k] for k in ids] for j in ids], [gram[i][j] for j in ids])
        correlation = [gram[i][j]-sum(b*gram[k][j] for k,b in zip(ids,beta)) for j in range(n)]
        assert correlation[i] > 0 and all(correlation[j] == 0 for j in ids)
        # This is MG-I. Negating it gives the error iteration.
        defect.append([v/correlation[i]-int(i==j) for j, v in enumerate(correlation)])
    growth = min(map(sum,defect))
    assert all(v >= 0 for row in defect for v in row) and growth > F(1522,1000)
    # P=I-1*weight^T. Compute P (MG-I) P with two rank-one updates.
    sums = list(map(sum,gram))
    weight = [v/sum(sums) for v in sums]
    right = [[v-sum(row)*w for v,w in zip(row,weight)] for row in defect]
    coarse = [sum(w*row[j] for w,row in zip(weight,right)) for j in range(n)]
    norm = max(sum(abs(v-c) for v,c in zip(row,coarse)) for row in right)
    assert F(641,1000) < norm < F(642,1000)
    print('Exact rational inequalities passed for 48 channels and four neighbours.')
    print('MG-I is entrywise nonnegative; every row sum exceeds 1.522.')
    print('The corrected infinity norm is strictly between 0.641 and 0.642.')


if __name__ == '__main__':
    main()

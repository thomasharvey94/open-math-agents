"""Certified Pearson error bound, retaining Wishart orientation on each plane."""
from functools import cache
from math import comb, isqrt


def cosines(levels, scale):
    """Outward integer enclosures for cos(j*pi/2**levels), j=0,...,2**levels."""
    bounds = [(scale,scale),(-scale,-scale)]
    for _ in range(levels):
        intervals = []
        for lo, hi in bounds:
            lower_sq = (scale+lo)*scale
            upper_sq = (scale+hi)*scale
            lower = isqrt(lower_sq//2)
            upper = isqrt(upper_sq//2)
            upper += int(2*upper**2 < upper_sq)
            intervals.append((lower,upper))
        bounds = intervals + [(-hi,-lo) for lo,hi in reversed(intervals[:-1])]
    return bounds


def upper_threshold(r, s, R, c, C, D):
    """Largest certified safe radial grid index for correlation r/R, cutoff s/R.

    The cosine of the Wishart orientation is at most c/C.  An upper error needs
    (rho+c*e)/sqrt(1-e²) >= q*sqrt((1-rho²)/(1-q²)).  Check its maximum
    over the full interval 0 <= e <= j/D, including the interior stationary point.
    """
    if s >= R:
        return D
    assert -R < r < R and r < s and -R < s < R
    a = R*R-s*s
    b = s*s*(R*R-r*r)*C*C
    extremum_below = (s >= 0 or (r*r*C*C-c*c*R*R)*a > b)
    def safe(j):
        if r < 0 and c > 0 and c*R*D <= -r*C*j and not extremum_below:
            return False
        val = r*D*C + R*c*j
        if val < 0 <= s:
            return True
        if s < 0 <= val:
            return False
        left = val*val*a
        right = b*(D*D-j*j)
        return left < right if s >= 0 else left > right
    # At zero the cosine is exactly rho < q. e=1 has zero probability.
    lo, hi = 0,D
    while hi-lo > 1:
        mid = (lo+hi)//2
        if safe(mid):
            lo = mid
        else:
            hi = mid
    return lo


@cache
def radial_grid(R=500,D=4096,levels=7):
    """Tolerance is 1/5; consecutive rho bins have width 1/R."""
    if R % 5 or R <= 5 or D <= 1 or levels < 1:
        raise ValueError("invalid certificate mesh")
    C = 1 << 24
    angles = [hi for lo,hi in cosines(levels,C)[:-1]]
    rows = []
    for lower in range(-R,R):
        r, s = lower+1, lower+R//5
        rows.append([upper_threshold(r,s,R,c,C,D) for c in angles])
    return rows


def certify(T,channels=32,R=500,D=4096,levels=7):
    if T < 4 or T%2 or channels < 2:
        raise ValueError("use an even record count >=4 and at least two channels")
    rows = radial_grid(R,D,levels)
    power = (T-2)//2
    @cache
    def numerator(j):
        return (D*D-j*j)**power
    upper = [sum(numerator(j) for j in row) for row in rows]
    pairs = comb(channels,2)
    k = max(range(2*R),key=lambda i:upper[i]+upper[-i-1])
    num = pairs*(upper[k]+upper[-k-1])
    den = (1<<levels)*D**(2*power)
    return num,den,(k-R,k+1-R)


def adaptive_certificate(T=374, R=24000, D=65536, levels=10):
    """Partition [0,1] until every correlation interval passes the exact 5% test."""
    if T < 4 or R%5 or D < 2 or levels < 1:
        raise ValueError("invalid record count or grid")
    C = 1 << 24
    angles = [hi for lo,hi in cosines(levels,C)[:-1]]
    sqrt_scale = (1<<24) if T%2 else 1
    den = len(angles)*D**(T-2)*sqrt_scale
    @cache
    def numerator(j):
        m = D*D-j*j
        if T%2:
            root = isqrt(m*sqrt_scale*sqrt_scale)
            root += int(root*root < m*sqrt_scale*sqrt_scale)
            return m**((T-3)//2)*root
        return m**((T-2)//2)
    def one_side(r,s):
        if s >= R:
            return 0
        return sum(numerator(upper_threshold(r,s,R,c,C,D)) for c in angles)
    pending = [(0,R)]
    accepted = []
    while pending:
        lo,hi = pending.pop()
        if hi-lo < R//5:
            upper = 496*(one_side(hi,lo+R//5)+one_side(-lo,R//5-hi))
            if 20*upper <= den:
                accepted.append((lo,hi,upper))
                continue
        if hi-lo == 1:
            return False, len(accepted), (lo,hi)
        mid = (lo+hi)//2
        pending.extend([(mid,hi),(lo,mid)])
    ordered = sorted(accepted)
    assert ordered[0][0]==0 and ordered[-1][1]==R
    assert all(a[1]==b[0] for a,b in zip(ordered,ordered[1:]))
    worst_millionths = max((u*10**6+den-1)//den for lo,hi,u in accepted)
    return True, len(accepted), worst_millionths


def null_lower_certificate(T=371,D=20000):
    """Outward rectangle integration of the exact null density and Bonferroni."""
    if T < 4 or D%5:
        raise ValueError("invalid record count or integration mesh")
    scale = 1<<24
    power = (T-4)//2
    lo_total = up_total = lo_tail = up_tail = 0
    for i in range(D+1):
        m = D*D-i*i
        top = bottom = m**power
        if T%2:
            root = isqrt(m*scale**2)
            bottom *= root
            top *= root+int(root**2 < m*scale**2)
        if i>0:
            lo_total += bottom
        if i<D:
            up_total += top
        if i>D//5:
            lo_tail += bottom
        if D//5<=i<D:
            up_tail += top
    # 496*p - comb(496,2)*p² <= P(any). Use opposite endpoints for the two terms.
    from fractions import Fraction
    p_lo = Fraction(lo_tail,up_total)
    p_hi = Fraction(up_tail,lo_total)
    prob_lo = 496*p_lo - comb(496,2)*p_hi**2
    return prob_lo > Fraction(1,20), (prob_lo.numerator*10**7)//prob_lo.denominator


def independent_ceiling(T=372):
    """Third-order inclusion-exclusion with an explicit allowance for triangles."""
    from fractions import Fraction
    from sample_plan import null_pair_tail_even
    p = null_pair_tail_even(Fraction(1,5),T)
    edges = comb(32,2)
    triangles = comb(32,3)
    upper = (edges*p - comb(edges,2)*p*p
             + (comb(edges,3)-triangles)*p**3 + triangles*p*p)
    return upper <= Fraction(1,20), (upper.numerator*10**7+upper.denominator-1)//upper.denominator


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true", help="also check the finer 373-record grid")
    args = parser.parse_args()
    print("All correlation matrices, 374 records:", adaptive_certificate(), flush=True)
    print("Independent channels, 371 records:", null_lower_certificate(), flush=True)
    print("Independent channels, 372 records:", independent_ceiling(), flush=True)
    if args.full:
        print("All correlation matrices, 373 records:",
              adaptive_certificate(T=373, R=96000, D=524288, levels=13), flush=True)

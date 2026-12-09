"""Independent high-precision check on a non-dyadic record and a non-dyadic grid."""
import mpmath as mp


def check(length, bandwidth_denominator):
    theta = mp.pi / bandwidth_denominator
    level = mp.mpf(length**2-1)/4
    t = [mp.mpf(i)-(mp.mpf(length)-1)/2 for i in range(length)]
    a = mp.matrix(length)
    jacobi = mp.matrix(length)
    for i in range(length):
        for j in range(length):
            d = i-j
            a[i,j] = mp.sin(theta*d)/(mp.pi*d) if d else theta/mp.pi
        jacobi[i,i] = t[i]**2*mp.cos(theta)
        if i:
            jacobi[i,i-1] = jacobi[i-1,i] = mp.mpf(i*(length-i))/2
    eig = mp.eigsy(a,eigvals_only=True)
    chi,vectors = mp.eigsy(jacobi)
    normalized = mp.matrix(length)
    for i in range(1,length):
        degree_product = (level-t[i]**2)*(level-t[i-1]**2)
        normalized[i,i-1] = normalized[i-1,i] = jacobi[i,i-1]/mp.sqrt(degree_product)
    rho = mp.eigsy(normalized,eigvals_only=True)
    critical = mp.acos(rho[length-2])
    assert theta<critical
    print(f"D={length}: one-positive-slope cutoff in units of pi/D = {mp.nstr(length*critical/mp.pi,7)}")
    slopes = []
    for k in range(length):
        v = vectors[:,k]
        assert mp.norm(a*v-eig[k]*v) < mp.mpf("1e-65")
        edge = mp.fsum(v[i]*mp.exp(mp.j*t[i]*theta) for i in range(length))
        slope = theta**2*(chi[k]-level*mp.cos(theta))*abs(edge)**2/(3*mp.pi*mp.sin(theta))
        assert (slope>0)==(k==length-1)
        slopes.append(slope)
    previous = None
    for m in (63,127,255):
        b = mp.matrix(length)
        for i in range(length):
            for j in range(length):
                z = (i-j)*theta/m
                b[i,j] = a[i,j]*(z/mp.sin(z) if z else 1)
        roots = mp.eigsy(b,eigvals_only=True)
        relative = [abs((roots[k]-eig[k])*m*m/slopes[k]-1) for k in range(length)]
        assert all((roots[k]-eig[k])*slopes[k]>0 for k in range(length))
        if previous is not None:
            assert max(relative)<previous/2
        previous = max(relative)
        print(f"D={length}, theta=pi/{bandwidth_denominator}, midpoint cells={m}: "
              f"max relative discrepancy of leading bias = {mp.nstr(max(relative),6)}")


if __name__=="__main__":
    mp.mp.dps = 85
    check(9,12)
    check(12,18)

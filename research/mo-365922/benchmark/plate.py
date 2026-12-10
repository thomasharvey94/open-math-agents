"""Certified modal plate temperatures and an independent finite-volume check."""

from math import ceil, floor

from flint import arb, arb_mat, ctx
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


ctx.dps = 55
K = 167
INLET = 25
HEAT = 15000  # W per metre of width
ALPHA = arb(1)/4
H = arb(1)/10
ZETA = arb(400)/K


def coupling_numeric(m):
    i = np.arange(m)[:, None]
    j = np.arange(m)[None, :]

    def q(n):
        return np.divide(2*(n % 2), n, out=np.zeros(n.shape), where=(n != 0))

    cross = (q(j+i) + q(j-i))/np.pi
    cross[0, :] /= np.sqrt(2)
    cross[:, 0] = 0
    return cross


def modal(s, m):
    alpha, thick, zeta = (float(k) for k in (ALPHA,H,ZETA))
    g = s*HEAT/K
    j = np.arange(m)
    k = np.pi*j
    tanh = np.tanh(k*thick)
    mat = np.diag(k*tanh-s*zeta) + alpha*coupling_numeric(m)*tanh
    xcos = np.divide(-2*np.sqrt(2)*(j % 2), k*k, out=np.zeros_like(k), where=(k != 0))
    xcos[0] = 0.5
    rhs = -g*alpha*xcos
    rhs[0] -= g
    return np.linalg.solve(mat, rhs)


def enclosure(a, s):
    """Use the residual of a finite rational cosine polynomial in the continuum operator."""
    a = [arb(repr(float(x))) for x in a]
    m = len(a)
    pi = arb.pi()
    sqrt2 = arb(2).sqrt()
    g = arb(s*HEAT)/K
    k = [pi*i for i in range(m)]
    th = [(u*H).tanh() for u in k]
    dtn = [u*v for u,v in zip(k,th)]
    c = [ai*(di-s*ZETA) for ai,di in zip(a,dtn)]
    d = [ALPHA*ai*ti for ai,ti in zip(a,th)]

    def q(i):
        return arb(2)/i if i % 2 else arb(0)

    cross = [[(q(j+i)+q(j-i))/pi if i else sqrt2*q(j)/pi
              for j in range(m)] for i in range(m)]
    cd = (arb_mat([c])*arb_mat(cross)*arb_mat([[di] for di in d]))[0,0]
    cos_force = [1+ALPHA/2] + [-ALPHA*sqrt2*(2*(j % 2))/k[j]**2 for j in range(1,m)]
    sin_force = [arb(0)] + [
        sqrt2*(2*(j % 2) - ALPHA*(-1)**j)/k[j] for j in range(1,m)
    ]
    norm_sq = (sum(ci**2 for ci in c) + sum(di**2 for di in d) + 2*cd
               + 2*g*sum(ci*fi for ci,fi in zip(c,cos_force))
               + 2*g*sum(di*fi for di,fi in zip(d,sin_force))
               + g*g*(1+ALPHA+ALPHA**2/3))
    residual = norm_sq.nonnegative_part().sqrt()

    # S_j increases with j. Once S_j>ζ, all later distances only increase.
    if not dtn[-1] > ZETA:
        raise ValueError("retain modes on both sides of the proposed spectral gap")
    gap = min((di-s*ZETA).abs_lower() for di in dtn)
    if not gap > ALPHA:
        raise ValueError("operator bound is inconclusive near this resonance")
    error_l2 = residual/(gap-ALPHA)
    error_sup = error_l2 + (residual+(ZETA+ALPHA)*error_l2)/(arb(3).sqrt()*(pi*H).tanh())

    # Reflect in the insulated vertical sides; the maximum is on the top or bottom.
    points = 1024
    aa = [sqrt2*ai for ai in a]
    aa[0] = a[0]
    bottom = [ai/(ki*H).cosh() for ai,ki in zip(aa,k)]
    slope = sum(ai.abs_upper()*ki for ai,ki in zip(aa,k))
    maxima = []
    for i in range(points+1):
        cosines = [(ki*i/points).cos() for ki in k]
        maxima.append(INLET+sum(v*b for v,b in zip(aa,cosines)))
        maxima.append(INLET-g*H+sum(v*b for v,b in zip(bottom,cosines)))
    max_lower = max(v.lower() for v in maxima)-error_sup
    max_upper = max(v.upper() for v in maxima)+error_sup+slope/(2*points)
    return residual, gap, error_sup, max_lower, max_upper


def control_volume(s, nx, ny):
    """Integrate each constant-wall cell's coolant ODE exactly within the cell."""
    dx = 1/nx
    dy = float(H)/ny
    zeta = float(ZETA)
    alpha = float(ALPHA)
    g = s*HEAT/K
    r = np.exp(-alpha*dx)
    one_minus_r = -np.expm1(-alpha*dx)
    h = s*zeta*one_minus_r/(alpha*dx)
    count = nx*ny+2*nx+1
    rhs = np.zeros(count)
    row, col, values = [], [], []

    def put(i, j, value):
        row.append(i)
        col.append(j)
        values.append(value)

    def wall(i):
        return nx*ny+i

    def water(i):
        return nx*ny+nx+i

    for i in range(nx):
        for j in range(ny):
            p = i*ny+j
            for k,l,w in ((i-1,j,dx**-2), (i+1,j,dx**-2),
                          (i,j-1,dy**-2), (i,j+1,dy**-2)):
                if 0 <= k < nx and 0 <= l < ny:
                    put(p,p,w)
                    put(p,k*ny+l,-w)
            if j == 0:
                rhs[p] -= g/dy
            if j == ny-1:
                put(p,wall(i),-h/dy)
                put(p,water(i),h/dy)
                put(wall(i),wall(i),1-h*dy/2)
                put(wall(i),water(i),h*dy/2)
                put(wall(i),p,-1)
        put(water(i+1),water(i+1),1)
        put(water(i+1),water(i),-r)
        put(water(i+1),wall(i),-one_minus_r)
    put(water(0),water(0),1)
    mat = coo_matrix((values,(row,col)),shape=(count,count)).tocsr()
    x = spsolve(mat,rhs)
    surface = x[wall(0):wall(nx)]
    coolant = x[water(0):]
    bottom = x[:nx*ny:ny]-g*dy/2
    top_out = -K*dx*h*sum(surface-coolant[:-1])
    bottom_out = K*g
    fluid_gain = K*float(ZETA/ALPHA)*coolant[-1]
    max_plate = INLET + max(np.max(surface),np.max(bottom))
    return max_plate, INLET+coolant[-1], top_out, bottom_out, fluid_gain, np.max(abs(mat@x-rhs))


def report():
    for sign, label in ((1,"literal"),(-1,"conservative")):
        print(label)
        a = modal(sign,128)
        residual,gap,error,left,right = enclosure(a,sign)
        lo = floor(np.nextafter(float(left.lower()),-np.inf)*1000)/1000
        hi = ceil(np.nextafter(float(right.upper()),np.inf)*1000)/1000
        assert left > arb(str(lo)) and right < arb(str(hi))
        assert hi < 76 if sign == 1 else lo > 76
        print(f"  modal gap > {floor(100*float(gap.lower()))/100:.2f}, "
              f"residual < {ceil(1e8*float(residual.upper()))/1e8:.8f}, "
              f"field error < {ceil(1e5*float(error.upper()))/1e5:.5f} C "
              f"max T in [{lo:.3f}, {hi:.3f}] C")
        for nx in (64,128,256):
            m,out,top,bottom,gain,r = control_volume(sign,nx,nx//8)
            assert abs(top+bottom) < 0.001 and abs(gain-HEAT) < 0.001
            if sign == -1:
                assert abs(top-gain) < 0.001
            print(f"  FV {nx}x{nx//8}: max T={m:.6f} C outlet={out:.8f} C "
                  f"plate top/bottom outward={top:+.5f}/{bottom:+.5f} W/m "
                  f"fluid gain={gain:+.5f} W/m residual={r:.3g}")


if __name__ == "__main__":
    report()

"""Exact replay of the finite square-patch bound. Use --figure to render the SVG."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys


def coefficients(weights,q,r):
    a,b,c,d = weights
    raw = a,b*q,c*r,d*q*r
    return tuple(x/sum(raw) for x in raw)


def diagonal(x,y):
    if x <= y:
        return 1-y,0,y-x,x
    return 1-x,x-y,0,y


def blend(p,control):
    return tuple(sum(w*x for w,x in zip(p,axis)) for axis in zip(*control))


def verify():
    control = [(0,0,0),(100,0,0),(0,100,0),(100,100,F(12,5))]
    skew = [(0,2,-3),(5,-2,1),(-4,6,7),(8,1,0)]
    times = [F(1,4),F(1),F(2),F(7),F(22),F(23),F(75)]
    raw_parameters = [F(i,11) for i in range(1,25)]
    checked = 0
    for t in times:
        for g,h,k in [(F(1),F(1),F(1)),(F(2),F(3,5),F(7,2)),(F(11),F(4),F(1,9))]:
            weights = g*t,g*h,g*k,g*h*k*t
            qa,ra = 1/h,1/k
            centre = coefficients(weights,qa,ra)
            assert centre[1]+centre[3] == centre[2]+centre[3] == F(1,2)
            assert min(centre[1:3]) == 1/(2*(1+t))
            for q,r in [*product(raw_parameters,repeat=2),(qa,ra)]:
                p = coefficients(weights,q,r)
                a,b,c,d = p
                assert a*d == t*t*b*c
                x,y = b+d,c+d
                tri = diagonal(x,y)
                gap = min(b,c)
                assert gap <= 1/(2*(1+t))
                assert tri == (a+gap,b-gap,c-gap,d+gap)
                for controls in (control,skew):
                    actual = tuple(k-l for k,l in zip(blend(p,controls),blend(tri,controls)))
                    twist = tuple(A-B-C+D for A,B,C,D in zip(*controls))
                    assert actual == tuple(-gap*z for z in twist)
                checked += 1
    for t in (22,23):
        p = coefficients((F(t),F(1),F(1),F(t)),F(1),F(1))
        xyz = blend(p,control)
        target = blend(diagonal(F(1,2),F(1,2)),control)
        error = target[2]-xyz[2]
        assert xyz[:2] == target[:2] == (50,50)
        assert error == F(12,5)/(2*(1+t))
        print(f"t={t}: centre error {error} mm; {float(1000*error):.4f} micrometres")
        assert (error <= F(1,20)) == (t >= 23)
    for p in [(F(1,3),F(2,3),0,0),(0,F(7,8),0,F(1,8)),
              (0,0,F(1,4),F(3,4)),(F(2,7),0,F(5,7),0)]:
        assert diagonal(p[1]+p[3],p[2]+p[3]) == p
    print(f"{checked:,} rational patch evaluations, two distinct control nets,"
          " four edges checked; equality attained for all 21 positive weight choices")


def figure():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import numpy as np
    grid = np.linspace(0,1,301)
    X,Y = np.meshgrid(grid,grid)
    lo,hi = np.minimum(X,Y),np.maximum(X,Y)
    t = 23
    k = t*t*(hi-lo)+1-hi+lo
    prod = lo*(1-hi)
    delta = 2*prod/(k+np.sqrt(k*k+4*(t*t-1)*prod))
    surface_error = 2400*delta
    assert np.isclose(surface_error.max(),50) and np.isclose(surface_error[150,150],50)
    with plt.rc_context({'svg.fonttype':'none','font.size':10,'axes.spines.top':False,
                         'axes.spines.right':False}):
        fig,(ax,bx) = plt.subplots(1,2,figsize=(10,4.45),layout='constrained')
        mesh = ax.pcolormesh(100*X,100*Y,surface_error,shading='auto',cmap='viridis',
                             vmin=0,vmax=50,rasterized=True)
        ax.plot(50,50,'o',mec='white',mfc='none',ms=7,mew=1.6)
        ax.set(aspect='equal',xlabel='Moment-matched x (mm)',ylabel='Moment-matched y (mm)',
               title='Error across the patch at t = 23')
        cb = fig.colorbar(mesh,ax=ax,shrink=.76)
        cb.set_label('Height error (µm)')
        ts = np.linspace(1,60,300)
        bx.plot(ts,1200/(1+ts),lw=2.5,color='#136476')
        bx.axhline(50,color='#8c3f20',ls='--',lw=1)
        bx.plot([23],[50],'o',mfc='#8c3f20',mec='white',ms=8)
        bx.annotate('t = 23 meets 50 µm',(23,50),(27,93),arrowprops={'arrowstyle':'-'},
                    fontsize=10)
        bx.set(yscale='log',xlabel='Diagonal weight t',ylabel='Maximum height error (µm)',
               xlim=(0,60),ylim=(16,700),title='Weight needed for a tolerance')
        bx.set_yticks([20,50,100,200,400,600],labels=['20','50','100','200','400','600'])
        bx.grid(axis='y',alpha=.18)
        fig.suptitle('100 mm square CAD panel with one corner raised 2.4 mm',fontsize=14)
        fig.savefig(Path(__file__).with_name('patch-clearance.svg'),metadata={'Date':None})
        plt.close(fig)


if __name__ == '__main__':
    verify()
    if '--figure' in sys.argv:
        figure()

"""NOAA baseline-observatory footprint; exact B&B bounds a float-generated candidate."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import asin, atan2, cos, degrees, radians, sin
from pathlib import Path
import sys
from time import perf_counter

sys.path.insert(0,str(Path(__file__).resolve().parent))
from stereo import Footprint, chart, dot
from coordinates import coordinate_error, transfer


STATIONS = [('BRW',71.323,-156.611),('MLO',19.536,-155.576),
            ('SMO',-14.247,-170.564),('SPO',-89.980,-24.800)]


def fixed_point(lat,lon):
    lat,lon = radians(lat),radians(lon)
    p = cos(lat)*cos(lon),cos(lat)*sin(lon),sin(lat)
    d = 10**11
    x,y = [F(round(v/(1+abs(p[2]))*d),d) for v in p[:2]]
    return chart(x,y,1 if p[2]>=0 else -1)


def candidate(model):
    import numpy as np
    from scipy.optimize import minimize
    points = np.asarray(model.points,dtype=float)
    faces = np.asarray([f for f,a,h in model.faces])
    normals = np.asarray([a for f,a,h in model.faces],dtype=float)
    offsets = np.asarray([h for f,a,h in model.faces],dtype=float)
    def loss(x,sign):
        s = np.array(chart(*x,sign))
        den = 1-points@s
        if den.min()<=1e-12:
            return 1e12
        return (2*np.maximum(normals@s-offsets,0)/np.prod(den[faces],axis=1)).sum()
    best = float('inf'),None
    for sign in (-1,1):
        for x in (-.7,0,.7):
            for y in (-.7,0,.7):
                r = minimize(loss,(x,y),args=(sign,),method='Nelder-Mead',
                             bounds=((-1,1),(-1,1)),options={'xatol':1e-11,'fatol':1e-12})
                if r.fun<best[0]:
                    scale = 10**6
                    best = r.fun,chart(*(F(round(z*scale),scale) for z in r.x),sign)
    return best[1]


def run(tol,search=False):
    pts = [fixed_point(lat,lon) for _,lat,lon in STATIONS]
    model = Footprint(pts)
    start = perf_counter()
    initial = candidate(model) if search else tuple(F(v,66365887469) for v in
                                                    (66081521664,5667815424,-2353589267))
    result = model.certify(initial,tol)
    delta = coordinate_error(STATIONS,pts)
    true_lower,true_upper = transfer(model,result,delta)
    s = result.pole
    refs = {}
    for label,pole in [('north pole',(F(0),F(0),F(1))),
                       ('south pole',(F(0),F(0),F(-1))),
                       ('Greenwich equator',(F(1),F(0),F(0)))]:
        area = model.area(pole)
        assert area==model.projected_area(pole)
        refs[label] = float(area)
    def serial(s):
        return list(map(str,s))
    return {'network':'NOAA staffed atmospheric baseline observatories',
            'stations':[{'code':name,'latitude':lat,'longitude':lon,'unit_vector':serial(p)}
                        for (name,lat,lon),p in zip(STATIONS,pts)],
            'lower':str(result.lower),'upper':str(result.upper),
            'area_interval':[float(result.lower),float(result.upper)],
            'coordinate_chord_error':str(delta),
            'geographic_lower':str(true_lower),'geographic_upper':str(true_upper),
            'geographic_area_interval':[float(true_lower),float(true_upper)],
            'relative_gap':float((result.upper-result.lower)/result.upper),
            'pole':serial(s),'pole_lat_lon':[degrees(asin(float(s[2]))),degrees(atan2(float(s[1]),float(s[0])))],
            'reference_areas':refs,'inscribed_radius':float(model.radius),
            'boxes':result.boxes,'cap_boxes':result.cap_boxes,'depth':result.deepest,
            'seconds':round(perf_counter()-start,3)}


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--tolerance',default='1/100000')
    parser.add_argument('--search',action='store_true',help='also rerun optional SciPy incumbent search')
    args = parser.parse_args()
    print(json.dumps(run(F(args.tolerance),args.search),indent=2))

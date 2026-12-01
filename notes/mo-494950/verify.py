"""Independent certificate check for the two base cubical grids.

Each tile has six cells and is either in a single face or crosses one seam.
Develop the occupied face(s) into a common coordinate plane and check the
Cartesian-product condition there. This check uses no search code.
"""
from itertools import product
from pathlib import Path
import json
root=Path(__file__).resolve().parent

def normals(m,p):
    return [(j,1 if a>0 else -1) for j,a in enumerate(p) if abs(a)==m]
def corner(m,p):
    normal,=normals(m,p)
    assert all(a in range(1-m,m,2) for j,a in enumerate(p) if j!=normal[0])
    return normal
def check(m,tiles):
    seen=set()
    assert len(tiles)==m*m
    for points in tiles:
        points=[tuple(p) for p in points]
        assert len(set(points))==6 and seen.isdisjoint(points)
        seen.update(points)
        faces={corner(m,p) for p in points}
        assert 1<=len(faces)<=2
        if len(faces)==1:
            (a,_),=faces
            flat={tuple(v for j,v in enumerate(p) if j!=a) for p in points}
        else:
            (a,sa),(b,sb)=sorted(faces)
            assert a!=b
            c=3-a-b
            flat={(p[c], -(m-sb*p[b]) if p[a]==sa*m else m-sa*p[a]) for p in points}
        x=sorted({a for a,b in flat});y=sorted({b for a,b in flat})
        assert sorted([len(x),len(y)])==[2,3] and set(product(x,y))==flat
        assert all(b-a==2 for a,b in zip(x,x[1:])) and all(b-a==2 for a,b in zip(y,y[1:]))
    assert len(seen)==6*m*m
    print('side',m,':',len(tiles),'congruent 2-by-3 rectangles, exact surface cover')
    return seen
if __name__=='__main__':
    for m in (5,7):check(m,json.loads((root/f'{m*m}-cover.json').read_text()))


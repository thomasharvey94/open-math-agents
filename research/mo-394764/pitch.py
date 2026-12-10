"""Check all visible cuts and the minimum isotropic pitch of the eight-pin example."""
from fractions import Fraction as F
from itertools import combinations
from math import sqrt


PINS = {1:(4,7),2:(3,5),3:(5,5),4:(3,3),5:(5,3),6:(4,1),7:(1,4),8:(7,4)}


def sub(p,q):
    return p[0]-q[0], p[1]-q[1]


def cross(p,q):
    return p[0]*q[1]-p[1]*q[0]


def along(i,j,t):
    return tuple(a+t*(b-a) for a,b in zip(PINS[i],PINS[j]))


# Each of these four triangulation edges has exactly one prescribed crossing.
# Distinct rational fractions avoid incidences with other candidate cuts.
WIRES = ((PINS[6],along(4,5,F(17,31)),along(3,5,F(19,37)),PINS[8]),
         (PINS[1],along(2,3,F(23,41)),along(2,4,F(29,47)),PINS[7]))


def hits(c,d,a,b):
    x,y = sub(d,c), sub(b,a)
    det = cross(x,y)
    if det == 0:
        assert cross(sub(a,c),x) != 0, "collinear segments require separate handling"
        return None
    t = F(cross(sub(a,c),y),det)
    u = F(cross(sub(a,c),x),det)
    return t,u,1 if det>0 else -1


def visible(i,j):
    a,b = PINS[i],PINS[j]
    d = sub(b,a)
    for k,p in PINS.items():
        if k in (i,j):
            continue
        if cross(sub(p,a),d)==0 and sum(v*w for v,w in zip(sub(p,a),sub(p,b)))<0:
            return False
    return True


def crossings(i,j,wire):
    count = signed = 0
    axis = sub(PINS[j],PINS[i])
    for k,(a,b) in enumerate(zip(wire,wire[1:])):
        result = hits(PINS[i],PINS[j],a,b)
        if result is None:
            continue
        t,u,sign = result
        if 0 <= t <= 1 and 0 <= u <= 1:
            if t in (0,1) and ((u==0 and a==wire[0]) or (u==1 and b==wire[-1])):
                continue  # Incident terminal; the source theorem counts only interior wire points.
            assert 0<t<1
            if u==1:
                continue  # A bend on the cut is counted on its departing segment.
            if u==0:
                assert k>0
                before = cross(axis,sub(wire[k-1],PINS[i]))
                after = cross(axis,sub(b,PINS[i]))
                assert before and after
                sign = (int(after>0)-int(before>0))
            count += 1
            signed += sign
    return count,signed


def verify():
    for e,f in combinations([(w,k,a,b) for w,wire in enumerate(WIRES)
                               for k,(a,b) in enumerate(zip(wire,wire[1:]))],2):
        w,k,a,b=e
        w2,j,c,d=f
        if w==w2 and abs(k-j)==1:
            continue
        meet=hits(a,b,c,d)
        assert meet is None or not (0<=meet[0]<=1 and 0<=meet[1]<=1)
    edges={tuple(sorted((i,j))) for tri in ((1,2,3),(2,3,4),(3,4,5),
                                             (4,5,6),(2,4,7),(3,5,8))
           for i,j in combinations(tri,2)}
    actual=[{edge for edge in edges if crossings(*edge,wire)[0]} for wire in WIRES]
    assert actual==[{(4,5),(3,5)},{(2,3),(2,4)}]
    result = {}
    for i,j in combinations(PINS,2):
        if not visible(i,j):
            continue
        cr = [crossings(i,j,wire) for wire in WIRES]
        dx,dy = sub(PINS[i],PINS[j])
        d2 = dx*dx+dy*dy
        load = 1+sum(n for n,_ in cr)
        result[i,j] = (F(load*load,d2),cr)
    # Separate proof of necessity: 2 and 5 are nonterminal obstacles for both
    # routes. Their signed intersection numbers with the oriented 2--5 arc
    # cannot change under fixed-endpoint homotopies avoiding the two obstacles.
    critical,cr = result[2,5]
    assert sorted(s for _,s in cr)==[-1,1] and all(n==1 for n,_ in cr)
    assert critical==F(9,8)
    assert [pair for pair,(level,_) in result.items() if level>1]==[(2,5)]
    assert len(result)==28 and all(result[edge][0]<=1 for edge in edges)
    print("Visible pin-pair cuts checked:",len(result))
    print("Squared minimum layout scale:",critical,"scale:",sqrt(critical))
    print("Maximum common trace width and pin diameter:",sqrt(1/critical))
    return result


if __name__ == "__main__":
    verify()

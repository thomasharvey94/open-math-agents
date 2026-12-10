"""Count how many corridor tests can be dropped with certified conservative bounds."""
from itertools import combinations
from pitch import PINS, WIRES, cross, sub, visible


FACES = ((1,2,3),(2,3,4),(3,4,5),(4,5,6),(2,4,7),(3,5,8))
INTERIOR_PORT_EDGES = {(4,5),(3,5),(2,3),(2,4)}
TERMINAL_STUBS = {(1,2,3):1,(2,4,7):1,(4,5,6):1,(3,5,8):1}


def orient(a,b,p):
    return cross(sub(b,a),sub(p,a))


def bracket(a,b,points):
    sides = [orient(a,b,p) for p in points]
    return min(sides) <= 0 <= max(sides)


def verify_screen():
    occupancy = {}
    for face in FACES:
        edge_ports = sum(tuple(sorted(edge)) in INTERIOR_PORT_EDGES for edge in combinations(face,2))
        ports = edge_ports + TERMINAL_STUBS.get(face,0)
        assert ports % 2 == 0
        occupancy[face] = ports//2
    assert all(n==1 for n in occupancy.values())
    triangle_safe,sign_safe,unresolved = [],[],[]
    for pair in combinations(PINS,2):
        if not visible(*pair):continue
        a,b = [PINS[i] for i in pair]
        length_sq = sum(t*t for t in sub(b,a))
        upper = sum(n for face,n in occupancy.items() if bracket(a,b,[PINS[i] for i in face]))
        sign_upper = 0
        for wire in WIRES:
            for p,q in zip(wire,wire[1:]):
                assert orient(a,b,p) or orient(a,b,q), 'collinear piece needs fallback'
                sign_upper += bracket(a,b,[p,q]) and bracket(p,q,[a,b])
        assert sign_upper <= upper
        if (1+upper)**2<=length_sq: triangle_safe.append(pair)
        elif (1+sign_upper)**2<=length_sq: sign_safe.append(pair)
        else: unresolved.append(pair)
    assert (2,5) in unresolved
    assert len(triangle_safe)+len(sign_safe)+len(unresolved)==28
    return triangle_safe,sign_safe,unresolved


if __name__=='__main__':
    for label,rows in zip(('triangle occupancy alone','additional two-sign certificates','remaining for exact review'),verify_screen()):
        print(label,len(rows),rows)

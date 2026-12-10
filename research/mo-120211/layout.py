"""Verify an exact straight-line drawing of a finite simple graph from JSON."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def checked_layout(points,edges):
    """Return all interior contacts; reject invalid vertex or simple-graph inputs."""
    points = [tuple(Fraction(x) for x in p) for p in points]
    if any(len(p)!=2 for p in points) or len(set(points))!=len(points):
        raise ValueError("every vertex needs a distinct pair of coordinates")
    canonical = []
    for edge in edges:
        if len(edge)!=2 or any(type(i) is not int or not 1<=i<=len(points) for i in edge):
            raise ValueError(f"invalid vertex index in edge {edge}")
        u,v = sorted(edge)
        if u==v:
            raise ValueError(f"loop at vertex {u}")
        canonical.append((u,v))
    if len(set(canonical))!=len(canonical):
        raise ValueError("duplicate undirected edge")
    segments = [(points[u-1],points[v-1]) for u,v in canonical]
    contacts = []
    for edge,(a,b) in zip(canonical,segments):
        for i,c in enumerate(points,1):
            if i not in edge and det(a,b,c)==0:
                if all(min(x,y)<=z<=max(x,y) for x,y,z in zip(a,b,c)):
                    contacts.append({"vertex":i,"in_edge_interior":edge})
    # Collinear overlaps contain a nonendpoint vertex of at least one segment.
    for i,j in combinations(range(len(segments)),2):
        a,b = segments[i]
        c,d = segments[j]
        h,g = det(c,d,a),det(c,d,b)
        if h*g<0 and det(a,b,c)*det(a,b,d)<0:
            t = h/(h-g)
            point = [str(x+t*(y-x)) for x,y in zip(a,b)]
            contacts.append({"crossing_edges":[canonical[i],canonical[j]],"point":point})
    return contacts


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("layout",type=Path,help="JSON arrays points and edges, with vertex IDs starting at 1")
    parser.add_argument("--add",nargs=2,type=int,action="append",default=[],metavar=("U","V"))
    args = parser.parse_args()
    try:
        data = json.loads(args.layout.read_text(),parse_float=Fraction)
        contacts = checked_layout(data["points"],[*data["edges"],*args.add])
    except (KeyError,TypeError,ValueError,ArithmeticError) as e:
        parser.error(str(e))
    print(json.dumps({"crossing_free":not contacts,"contacts":contacts},indent=2))
    raise SystemExit(int(bool(contacts)))

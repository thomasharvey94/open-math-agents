"""Utah Teapot and icosphere surface-contact benchmark. Run with Python, NumPy and SciPy."""
import argparse
import hashlib
import json
import math
import re
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.spatial import ConvexHull


SCALE = 10**6
SOURCE = Path(__file__).with_name("utah-teapot.bezier")
SOURCE_HASH = "22d59967e342b8e6f2b4e78e8db50a44f5aa370661f069b478ae8d0d76d9395e"


def teapot():
    raw = SOURCE.read_bytes().replace(b"\r\n",b"\n")
    assert hashlib.sha256(raw).hexdigest() == SOURCE_HASH
    points = re.findall(r"pt\(\s*([^()]+?)\s*\)", raw.decode("ascii"))
    patches = np.array([[float(t) for t in p.split(",")] for p in points]).reshape(-1, 4, 4, 3)
    t = np.linspace(0, 1, 5)
    basis = np.array([(1-t)**3, 3*t*(1-t)**2, 3*t*t*(1-t), t**3]).T
    vertices, faces, indices = [], [], {}
    for patch in patches:
        xyz = np.einsum("ui,vj,ijc->uvc", basis, basis, patch)
        index = np.empty((len(t), len(t)), dtype=int)
        for (i, j), _ in np.ndenumerate(index):
            v = tuple(np.rint(xyz[i, j]*SCALE).astype(int))
            if v not in indices:
                indices[v] = len(vertices)
                vertices.append(v)
            index[i, j] = indices[v]
        for i in range(len(t)-1):
            for j in range(len(t)-1):
                a,b,c,d = index[i,j], index[i+1,j], index[i+1,j+1], index[i,j+1]
                for tri in ((a,b,c), (a,c,d)):
                    if len(set(tri)) == 3:
                        faces.append(tri)
    return np.array(vertices), np.array(faces)


def icosphere():
    phi = (1+math.sqrt(5))/2
    seeds = {(0, a, b*phi) for a in (-1,1) for b in (-1,1)}
    vertices = sorted(seeds | {(z,x,y) for x,y,z in seeds} | {(y,z,x) for x,y,z in seeds})
    v = np.array(vertices)
    v = v / np.linalg.norm(v, axis=1)[:,None]
    faces = ConvexHull(v).simplices
    for _ in range(2):
        pts, midpoint, refined = v.tolist(), {}, []
        def mid(i,j):
            key = tuple(sorted((i,j)))
            if key not in midpoint:
                x = v[i]+v[j]
                midpoint[key] = len(pts)
                pts.append(x/np.linalg.norm(x))
            return midpoint[key]
        for i,j,k in faces:
            a,b,c = mid(i,j),mid(j,k),mid(k,i)
            refined.extend(((i,a,c),(a,j,b),(c,b,k),(a,b,c)))
        v,faces = np.array(pts),np.array(refined)
    return np.rint(v*(0.32*SCALE)).astype(int), faces


def spectrum(v, faces):
    edges = np.sort(np.concatenate((faces[:,[0,1]],faces[:,[1,2]],faces[:,[2,0]])),axis=1)
    i,j = np.unique(edges,axis=0).T
    adjacency = np.zeros((len(v),len(v)))
    adjacency[i,j] = adjacency[j,i] = 1
    return eigh(np.diag(adjacency.sum(axis=1))-adjacency)


def spectral_cut(values, k):
    # Keep repeated eigenvalues together: a basis rotation inside an eigenspace
    # must not change the projection, coefficient budget, or vertex radii.
    k = min(k,len(values))
    while 0 < k < len(values) and abs(values[k]-values[k-1]) < 1e-9:
        k += 1
    return k


def compress(v, faces, spectral, rank, band_size):
    values, basis = spectral
    assert values[rank] > 1e-8
    coeff = basis.T @ (v/SCALE)
    u = basis[:,rank:] / np.sqrt(values[rank:])
    c = np.sqrt(values[rank:,None]) * coeff[rank:]
    E = np.linalg.norm(c)
    radius = np.zeros(len(v))
    lo = 0
    while lo < len(c):
        hi = spectral_cut(values[rank:],lo+band_size) if band_size else len(c)
        radius += np.linalg.norm(c[lo:hi])*np.linalg.norm(u[:,lo:hi],axis=1)
        lo = hi
    approx = np.rint(SCALE*(basis[:,:rank] @ coeff[:rank])).astype(int)
    pad = np.ceil(SCALE*radius+2).astype(int)
    # This check is integer-exact on the benchmark meshes. It also covers rounding
    # of the nominal positions, so erroneous floating bounds cannot silently cull.
    for p,q,b in zip(v,approx,pad):
        assert sum((int(x)-int(y))**2 for x,y in zip(p,q)) <= int(b)**2
    a = u[faces[0]].mean(axis=0)
    d = np.array([0.,0.,E*np.linalg.norm(a)])
    witness = np.outer(a,d) / (a@a)
    assert np.allclose(a@witness,d) and np.isclose(np.linalg.norm(witness),E)
    return approx,pad


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def triangles_meet(a,b):
    """Separating axes of the triangle Minkowski difference; includes coplanar axes."""
    ea = [sub(a[(i+1)%3],a[i]) for i in range(3)]
    eb = [sub(b[(i+1)%3],b[i]) for i in range(3)]
    na,nb = cross(ea[0],ea[1]),cross(eb[0],eb[1])
    assert any(na) and any(nb)
    axes = [na,nb] + [cross(x,y) for x in ea for y in eb]
    if not any(cross(na,nb)):
        axes += [cross(na,e) for e in ea+eb]
    for axis in axes:
        if any(axis):
            pa,pb = [dot(axis,x) for x in a],[dot(axis,x) for x in b]
            if max(pa)<min(pb) or max(pb)<min(pa):
                return False
    return True


def check_primitives():
    a = [(0,0,0),(4,0,0),(0,4,0)]
    assert triangles_meet(a,[(1,1,-1),(1,1,1),(3,1,1)])  # transverse segment
    assert triangles_meet(a,[(4,0,0),(5,0,0),(4,1,0)])    # one shared vertex
    assert triangles_meet(a,[(1,1,0),(2,1,0),(1,2,0)])    # coplanar overlap
    assert not triangles_meet(a,[(3,3,0),(4,3,0),(3,4,0)])


@dataclass
class Node:
    lo: np.ndarray
    hi: np.ndarray
    ids: np.ndarray
    children: tuple = ()


class Tree:
    def __init__(self, vertices, faces, pad):
        self.faces = faces
        self.xyz = vertices
        self.low = (vertices-pad[:,None])[faces].min(axis=1)
        self.high = (vertices+pad[:,None])[faces].max(axis=1)
        def build(ids):
            node = Node(self.low[ids].min(axis=0), self.high[ids].max(axis=0),ids)
            if len(ids)>6:
                axis = (node.hi-node.lo).argmax()
                order = ids[np.argsort((self.low[ids,axis]+self.high[ids,axis]),kind="stable")]
                half = len(order)//2
                node.children = build(order[:half]),build(order[half:])
            return node
        self.root = build(np.arange(len(faces)))


def test(a,b,delta,exact):
    def separated(lo,hi,l,h):
        return np.any(hi < l+delta) or np.any(h+delta < lo)
    stack, nodes, tests = [(a.root,b.root)], 0, 0
    while stack:
        u,v = stack.pop()
        nodes += 1
        if separated(u.lo,u.hi,v.lo,v.hi):
            continue
        if u.children and (not v.children or len(u.ids)>=len(v.ids)):
            stack.extend((x,v) for x in u.children)
        elif v.children:
            stack.extend((u,y) for y in v.children)
        else:
            for i in u.ids:
                for j in v.ids:
                    if separated(a.low[i],a.high[i],b.low[j],b.high[j]):
                        continue
                    if not exact:
                        return True,nodes,tests
                    tests += 1
                    if triangles_meet(a.xyz[a.faces[i]].tolist(), (b.xyz[b.faces[j]]+delta).tolist()):
                        return True,nodes,tests
    return False,nodes,tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    check_primitives()
    xyz = [teapot(),icosphere()]
    for v,f in xyz:
        for a,b,c in v[f].tolist():
            assert any(cross(sub(b,a),sub(c,a)))
    specs = [spectrum(v,f) for v,f in xyz]
    full = [Tree(v,f,np.zeros(len(v),dtype=int)) for v,f in xyz]
    v,f = xyz[1]
    outer = Tree(2*v,f,np.zeros(len(v),dtype=int))
    assert not test(full[1],outer,np.zeros(3,dtype=int),True)[0]  # strict solid containment
    poses = [np.array([x,y,z]) for x in range(-4000000,4500001,250000)
             for y,z in [(1000000,50000),(1750000,0),(2400000,350000)]]
    truth = [test(*full,t,True) for t in poses]
    # Audit the tree against an exhaustive face-box comparison on three poses.
    for s in (5,33,90):
        a,b = full
        t = poses[s]
        pairs = np.argwhere(np.all((a.high[:,None]>=b.low+t) & (b.high+t>=a.low[:,None]),axis=2))
        exhaustive = any(triangles_meet(a.xyz[a.faces[i]].tolist(),
                                        (b.xyz[b.faces[j]]+t).tolist()) for i,j in pairs)
        assert exhaustive == truth[s][0]
    out = {"grid_units_per_model_unit":SCALE,
           "meshes":[{"vertices":len(v),"triangles":len(f)} for v,f in xyz],
           "poses":len(poses),"surface_contacts":sum(t[0] for t in truth),
           "baseline_node_pair_tests":sum(t[1] for t in truth),
           "baseline_triangle_pair_tests":sum(t[2] for t in truth),"ranks":[]}
    # Compare the same latent vertex fields with one tail energy versus multiple
    # frequency-band budgets. Also show what retaining more geometry buys.
    for ranks,band in [((12,12),0),((32,32),0),((80,80),0),((80,80),8),
                       ((140,140),0),((140,140),8),((240,150),8),((400,150),8)]:
        proxies = []
        ranks = [spectral_cut(spec[0],rank) for spec,rank in zip(specs,ranks)]
        for (v,f),spec,rank in zip(xyz,specs,ranks):
            approx,pad = compress(v,f,spec,rank,band)
            proxies.append(Tree(approx,f,pad))
        candidate = [test(*proxies,t,False) for t in poses]
        assert all(c[0] or not t[0] for c,t in zip(candidate,truth))
        out["ranks"].append({"retained_modes":list(ranks),"tail_band_size":band or "whole tail",
            "certified_clear":sum(not c[0] for c in candidate),
            "inconclusive":sum(c[0] for c in candidate),
            "inconclusive_but_clear":sum(c[0] and not t[0] for c,t in zip(candidate,truth)),
            "incorrect_clear":sum(not c[0] and t[0] for c,t in zip(candidate,truth)),
            "proxy_node_pair_tests":sum(c[1] for c in candidate)})
    result = json.dumps(out,indent=2)+"\n"
    if args.output:
        args.output.write_text(result,encoding="utf-8")
    print(result,end="")


if __name__ == "__main__":
    main()

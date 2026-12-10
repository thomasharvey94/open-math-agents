"""Rebuild the symmetric 2024 Hudson County road-centreline benchmark tariff.

Source: U.S. Census Bureau TIGER/Line. This independent derived table is not an
official Census product. No direction, turn, truck-access or curb-access model.
Usage: python street_metric.py JC-202404.zip tl_2024_34017_edges.zip --out DIRECTORY
"""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from statistics import median
from struct import iter_unpack,unpack_from
import sys
from zipfile import ZipFile

import networkx as nx

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bike_balance import distance,read_month,transport

ROAD_URL = "https://www2.census.gov/geo/tiger/TIGER2024/EDGES/tl_2024_34017_edges.zip"
ROAD_SHA = "e4a19aa81459035ecd2b8c54ea31fd99fc8eacd8a237e6e8bc6028c60a481dd9"
CLASSES = {"S1100","S1200","S1400","S1630","S1640"}
SNAP_CLASSES = {"S1200","S1400"}


def load_metric(path):
    """Return matrix[station_or_DEPOT][station_or_DEPOT] in integer metres."""
    with Path(path).open(newline="") as stream:
        rows = csv.reader(stream)
        corner,*names = next(rows)
        if corner!="id" or len(set(names))!=len(names):
            raise ValueError("invalid matrix column labels")
        result = {}
        for name,*values in rows:
            if name in result or len(values)!=len(names):
                raise ValueError("invalid matrix row")
            result[name] = dict(zip(names,map(int,values)))
    if list(result)!=names or any(result[i][i]!=0 or any(result[i][j]!=result[j][i] or
            result[i][j]<0 for j in names) for i in names):
        raise ValueError("expected a nonnegative symmetric distance matrix")
    return result


def ceil_length(squared,scale=F(1)):
    num = squared*scale.numerator**2
    return (isqrt(num-1)//scale.denominator+1) if num else 0


def project(point):
    lon,lat = point
    return ((round(lon*10**6)+74000000)*842,(round(lat*10**6)-40700000)*1110)


def road_rows(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=ROAD_SHA:
        raise ValueError("unexpected TIGER archive hash")
    with ZipFile(path) as z:
        prefix = "tl_2024_34017_edges"
        dbf = z.read(prefix+".dbf")
        shp = z.read(prefix+".shp")
    count,hsize,rsize = unpack_from("<IHH",dbf,4)
    offset,columns = 1,{}
    for k in range(32,hsize-1,32):
        name = dbf[k:k+11].split(b"\0")[0].decode()
        width = dbf[k+16]
        columns[name] = slice(offset,offset+width)
        offset += width
    assert offset==rsize and unpack_from("<I",shp,32)[0]==3
    pos = 100
    for i in range(count):
        rec,words = unpack_from(">II",shp,pos)
        data = shp[pos+8:pos+8+2*words]
        pos += 8+2*words
        row = dbf[hsize+i*rsize:hsize+(i+1)*rsize]
        assert rec==i+1 and row[:1]==b" "
        def field(k):
            return row[columns[k]].decode("ascii").strip()
        cls = field("MTFCC")
        if field("ROADFLG")!="Y" or field("EXTTYP")!="N" or cls not in CLASSES:
            continue
        kind = unpack_from("<I",data)[0]
        parts,n = unpack_from("<II",data,36)
        assert kind==3 and parts==1 and unpack_from("<I",data,44)[0]==0 and n>=2
        coords = [project(p) for p in iter_unpack("<dd",data[48:])]
        assert len(coords)==n
        yield int(field("TLID")),int(field("TNIDF")),int(field("TNIDT")),cls,coords
    assert pos==len(shp)


def nearest(point,segments):
    x,y = point
    best = None
    for tlid,i,ax,ay,dx,dy,sq in segments:
        vx,vy = x-ax,y-ay
        along = vx*dx+vy*dy
        if along<=0:
            numerator,denominator,t = vx*vx+vy*vy,1,0
        elif along>=sq:
            numerator,denominator,t = (vx-dx)**2+(vy-dy)**2,1,1
        else:
            numerator,denominator,t = (vx*dy-vy*dx)**2,sq,None
        if best is None or (numerator*best[1],tlid,i)<(best[0]*denominator,best[2],best[3]):
            best = numerator,denominator,tlid,i,F(along,sq) if t is None else F(t)
    num,den,tlid,i,t = best
    # ceil(sqrt(num/den)) in tenths of a millimetre.
    connector = ceil_length(num*den,F(1,den))
    return tlid,i,t,connector


def graph_and_snaps(roads,xy):
    topology = nx.Graph()
    endpoints = {}
    for _,u,v,_,p in roads:
        topology.add_edge(u,v)
        for node,pos in ((u,p[0]),(v,p[-1])):
            assert endpoints.setdefault(node,pos)==pos
    components = sorted(nx.connected_components(topology),key=lambda c:(-len(c),min(c)))
    main = components[0]
    kept = [row for row in roads if row[1] in main]
    segments = []
    for tlid,_,_,cls,p in kept:
        if cls in SNAP_CLASSES:
            for i,((ax,ay),(bx,by)) in enumerate(zip(p,p[1:])):
                dx,dy = bx-ax,by-ay
                if dx or dy:
                    segments.append((tlid,i,ax,ay,dx,dy,dx*dx+dy*dy))
    snaps = {name:nearest(point,segments) for name,point in xy.items()}
    cuts = defaultdict(dict)
    for name,(tlid,i,t,connector) in snaps.items():
        cuts[tlid,i].setdefault(t,[]).append((name,connector))
    graph = nx.Graph()
    def add(u,v,w):
        graph.add_edge(u,v,w=min(w,graph.get_edge_data(u,v,{}).get("w",w)))
    for tlid,u,v,_,p in kept:
        vertices = [u]+[(tlid,j) for j in range(1,len(p)-1)]+[v]
        for i,((ax,ay),(bx,by)) in enumerate(zip(p,p[1:])):
            sq = (bx-ax)**2+(by-ay)**2
            subdivision = {F(0):vertices[i],F(1):vertices[i+1]}
            for t,stations in cuts[tlid,i].items():
                node = subdivision.setdefault(t,(tlid,i,t))
                for name,c in stations:
                    add(name,node,c)
            split = sorted(subdivision.items())
            for (a,left),(b,right) in zip(split,split[1:]):
                add(left,right,ceil_length(sq,b-a))
    info = {"road_classes":sorted(CLASSES),"snap_classes":sorted(SNAP_CLASSES),
            "selected_shapes_by_class":dict(sorted(Counter(row[3] for row in roads).items())),
            "components":len(components),"largest_component_source_nodes":len(main),
            "largest_component_shapes":len(kept),"all_selected_source_nodes":len(topology)}
    return graph,snaps,info


def build(trips,roads_path,out):
    days,_,xy = read_month(trips)
    xy["DEPOT"] = (-50000*842,35000*1110)
    graph,snaps,info = graph_and_snaps(list(road_rows(roads_path)),xy)
    names = sorted(xy)
    matrix = {}
    for s in names:
        lengths = nx.single_source_dijkstra_path_length(graph,s,weight="w")
        matrix[s] = {t:(lengths[t]+9999)//10000 for t in names}
    pairs = [(distance(xy[s],xy[t]),matrix[s][t],s,t) for s,t in combinations(names,2)]
    assert all(b>=a>0 for a,b,_,_ in pairs)
    assert all(matrix[s][t]<=matrix[s][u]+matrix[u][t] for s in names for t in names for u in names)
    out.mkdir(parents=True,exist_ok=True)
    csvpath = out/"street_matrix.csv"
    with csvpath.open("w",newline="") as stream:
        writer = csv.writer(stream,lineterminator="\n")
        writer.writerow(["id"]+names)
        writer.writerows([s]+[matrix[s][t] for t in names] for s in names)
    assert load_metric(csvpath)==matrix
    ratios = [(b/a,s,t,a,b) for a,b,s,t in pairs]
    connectors = [c/10000 for _,_,_,c in snaps.values()]
    restoration = []
    for day,net in sorted(days.items()):
        send,take = sorted(k for k,v in net.items() if v>0),sorted(k for k,v in net.items() if v<0)
        a,b = [net[i] for i in send],[-net[j] for j in take]
        direct = [[distance(xy[i],xy[j]) for j in take] for i in send]
        street = [[matrix[i][j] for j in take] for i in send]
        best,x,_ = transport(a,b,direct)
        repriced = sum(x[i][j]*street[i][j] for i in range(len(a)) for j in range(len(b)))
        road_best,_,_ = transport(a,b,street)
        assert best<=road_best<=repriced
        restoration.append({"day":day,"straight_optimum_bike_m":best,
            "street_optimum_bike_m":road_best,"straight_plan_repriced_bike_m":repriced})
    info.update({"source":"U.S. Census Bureau, 2024 TIGER/Line, Hudson County NJ (34017)",
        "source_url":ROAD_URL,"source_sha256":ROAD_SHA,"tariff":"undirected projected road centreline metres with station access connectors",
        "source_reuse":"The source archive metadata permits use in products and publications with U.S. Census Bureau acknowledgement. TIGER/Line and Census TIGER are its registered trademarks.",
        "selection":"ROADFLG=Y, EXTTYP=N and primary, secondary, local, ramp or service-drive MTFCC; the largest source-node-connected component is used.",
        "construction":"Road NAD83 and station lon/lat enter the same benchmark microdegree planar map without a datum adjustment. Station median and depot points are projected onto the nearest secondary or local segment. Only identical TIGER endpoint IDs connect distinct source shapes. Round each subdivided segment and connector up to 0.1 mm and the total up to metres.",
        "limitations":"No one-way, turn, vehicle-access, grade separation beyond TIGER topology, curb, travel-time or out-of-county routes modeled. Independent derived product, not endorsed by the Census Bureau.",
        "points":len(names),"unordered_pairs":len(pairs),"straight_sum_m":sum(a for a,b,s,t in pairs),
        "street_sum_m":sum(b for a,b,s,t in pairs),"median_pair_ratio":median(r[0] for r in ratios),
        "max_pair_ratio":dict(zip(("ratio","from","to","straight_m","street_m"),max(ratios))),
        "connector_median_m":median(connectors),"connector_max_m":max(connectors),
        "restoration_totals":{key:sum(row[key] for row in restoration) for key in restoration[0] if key!="day"},
        "daily_restoration":restoration,
        "matrix_sha256":hashlib.sha256(csvpath.read_bytes()).hexdigest(),
        "snaps":{s:{"tlid":t,"shape_segment":i,"fraction":str(f),"connector_tenth_mm":c}
                 for s,(t,i,f,c) in sorted(snaps.items())}})
    (out/"street_metric.json").write_bytes((json.dumps(info,indent=2)+"\n").encode())
    return info


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trips",type=Path)
    parser.add_argument("roads",type=Path)
    parser.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    stats = build(args.trips,args.roads,args.out)
    print(json.dumps({k:v for k,v in stats.items() if k!="snaps"},indent=2))

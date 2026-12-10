"""Two independent certificates for the unweighted IEEE 14-bus test topology."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
from urllib.request import urlopen

from layout import checked_layout

URL = "https://raw.githubusercontent.com/MATPOWER/matpower/b6c85b0323d20fb801cab3377c803a285d730847/data/case14.m"
HASH = "2ffc4e1b734ae6c5e92dbe68b4e36010ed695a4bbcc4d065c74c4fbc39fcf3c1"
EDGES = [(1,2),(1,5),(2,3),(2,4),(2,5),(3,4),(4,5),(4,7),(4,9),(5,6),
         (6,11),(6,12),(6,13),(7,8),(7,9),(9,10),(9,14),(10,11),(12,13),(13,14)]
POINTS = [(3,2),(6,1),(4,3),(7,7),(0,0),(24,0),(10,8),(9,9),(14,4),
          (14,3),(15,2),(18,5),(18,6),(17,7)]
CYCLES = [[1,5,4,3,2],[1,2,5],[2,3,4],[2,4,9,10,11,6,5],
          [4,7,9],[9,14,13,12,6,11,10],[6,12,13]]
ADDED = (2,7)
REDRAW = [(4,3),(0,0),(4,2),(6,1),(6,6),(10,10),(24,0),(21,2),(21,3),
          (12,12),(11,11),(10,9),(9,8),(9,7)]


def verify_source(raw):
    if sha256(raw).hexdigest()!=HASH:
        raise ValueError("the source differs from the pinned MATPOWER case")
    def table(name):
        body = re.search(r"mpc\."+name+r"\s*=\s*\[(.*?)\];",raw.decode(),re.S)[1]
        return [line.split() for line in body.split(";") if line.strip()]
    assert [int(row[0]) for row in table("bus")]==list(range(1,15))
    rows = table("branch")
    assert len(rows)==20 and all(int(row[10])==1 for row in rows)
    assert [tuple(sorted((int(row[0]),int(row[1])))) for row in rows]==EDGES


def drawing():
    assert checked_layout(POINTS,EDGES)==[]
    augmented = EDGES+[ADDED]
    contacts = checked_layout(POINTS,augmented)
    assert contacts==[{"crossing_edges":[(4,9),ADDED],"point":["546/61","376/61"]}]
    assert checked_layout(REDRAW,augmented)==[]


def binary_basis():
    masks = []
    for cycle in CYCLES:
        assert len(set(cycle))==len(cycle)
        indices = [EDGES.index(tuple(sorted((u,v)))) for u,v in zip(cycle,cycle[1:]+cycle[:1])]
        masks.append(sum(1<<i for i in indices))
    maximum = max(sum((mask>>i)&1 for mask in masks) for i in range(len(EDGES)))
    assert maximum<=2
    span = {0}
    for mask in masks:
        translated = {mask^x for x in span}
        assert span.isdisjoint(translated)
        span |= translated
    # Gray order toggles edge ctz(j) from vector j-1 to j.
    incidence = [(1<<(u-1))^(1<<(v-1)) for u,v in EDGES]
    parity = mask = 0
    count = 1
    assert 0 in span
    for j in range(1,1<<len(EDGES)):
        bit = j&-j
        parity ^= incidence[bit.bit_length()-1]
        mask ^= bit
        assert (parity==0)==(mask in span)
        count += parity==0
    assert count==len(span)==2**len(CYCLES)
    return count,maximum


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run the certificate with Python assertions enabled (omit -O).")
    parser = ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--source",type=Path,help="verify a local copy of the pinned case14.m")
    group.add_argument("--fetch",action="store_true",help="also verify the pinned public source")
    args = parser.parse_args()
    if args.source:
        verify_source(args.source.read_bytes())
    elif args.fetch:
        with urlopen(URL,timeout=60) as response:
            verify_source(response.read())
    drawing()
    count,maximum = binary_basis()
    print(f"{len(POINTS)} buses, {len(EDGES)} simple active branches, exact crossing-free drawing")
    print(f"{1<<len(EDGES)} binary edge vectors tested, {count} flows, {len(CYCLES)} basis vectors, maximum edge use {maximum}")
    print("Hypothetical 2-7 crosses 4-9 at (546/61, 376/61) in the first schematic; a second exact drawing clears all 21 edges.")

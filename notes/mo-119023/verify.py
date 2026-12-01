"""Verify integral witnesses, their dihedral classes, and a separate upper bound."""
import json
from pathlib import Path
import hex as H
from sweep import all_families

data = json.loads(Path(__file__).with_name("hex-witnesses.json").read_text())
covered = set()
for key, polygon in data.items():
    mask = int(key)
    assert len(set(map(tuple, polygon))) == 6
    assert sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(polygon,polygon[1:]+polygon[:1])) > 0
    assert all(max(v)-min(v)<=6 for v in zip(*polygon))
    assert H.witness(polygon) == mask and mask != 0
    covered.add(mask)
classes = {min(H.orbit(f)) for f in covered}
assert len(covered) == 134 and len(classes) == 21
assert covered == all_families()
print("134 exact integral witnesses, 21 dihedral classes, exhaustive upper bound verified")

"""Build the submitted files and the local model of the reduction."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
rid = "mo-462058.R1.H2.R1"
ns = "OMA.R_mo_462058_R1_H2_R1"
prefix = """import OMAReductions.R_mo_462058_R1

/-!
# Reflected pixel pairs and the finite observation horizon
Credit: @thomasharvey94. Source: https://mathoverflow.net/questions/462058

Product compactness turns separation of each pair into a uniform finite
observation prefix for every fixed radius. Folding the two images across
the diagonal then leaves a profile question and an orientation question.
H1 and H2 use only the first and second raw moments, respectively.
H3 and H4 retain all histograms but have explicit local witnesses.
-/

namespace OMA.R_mo_462058_R1_H2_R1
open OMA.S_mo_462058 (Vertex neighbors walkSums)
open Filter Topology"""


def stripped(module):
    lines = (root / (module+".lean")).read_text(encoding="utf-8").splitlines()
    return "\n".join(line for line in lines if not line.startswith(("import ", "#print "))).strip()


def interior(module):
    return "\n".join(
        line for line in stripped(module).splitlines() if not line.startswith(("namespace ", "open ", "end OMA."))).strip()


def save(path, data):
    target = root / path
    contents = (data.strip()+"\n").encode()
    if "--check" in sys.argv:
        assert contents == target.read_bytes(), path
    else:
        target.write_bytes(contents)
    print(path, len(contents))


reduction = "\n\n".join([prefix, interior("Cases"), interior("Prefix"),
                         (root/"Resolve.inc").read_text(encoding="utf-8").strip(), "end "+ns])
save("reductions/"+rid+".lean", reduction)
save("Combined.lean", reduction.replace("import OMAReductions.R_mo_462058_R1", "import Parent")+
     "\n\n#print axioms "+ns+".main")
if "--reduction" in sys.argv:
    sys.exit(0)

for n, modules in [(1,"Moments Motion FoldOrder"),(2,"Moments Motion Polar Contrast Orientation")]:
    parts = ["import OMAReductions.R_mo_462058_R1_H2_R1", "-- Credit: @thomasharvey94"]
    parts.extend(stripped(m) for m in modules.split())
    parts.append((root/f"H{n}.inc").read_text(encoding="utf-8").strip())
    save(f"proofs/{rid}.H{n}.lean","\n\n".join(parts))

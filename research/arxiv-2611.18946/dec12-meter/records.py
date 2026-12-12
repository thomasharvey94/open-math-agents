"""Generate small integer checks from the published 15-minute data extract."""
import csv
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
with (here/"warehouse.csv").open() as f:
    rows=list(csv.reader(f))[1:]
    vals=[list(map(int,r[1:])) for r in rows]
if len(vals)!=284 or any(len(v)!=96 for v in vals):
    raise ValueError("Expected 284 days")
src=["import Mathlib", "", "/-! Each row contains the last reading from yesterday and the 16",
     "evening energy increments, all in Wh. Divide by 250 for kW. -/",
     "namespace Rebound.Data","",
     "def good (xs : List ℕ) : Prop := xs.length = 17 ∧ xs.headD 0 ≤ 22500 ∧",
     "  ∀ v ∈ xs.tail, v ≤ 20344",
     "instance (xs : List ℕ) : Decidable (good xs) := by unfold good; infer_instance",""]
for group in range(16):
    start=28+16*group
    src.append("-- "+rows[start][0]+" through "+rows[start+15][0])
    src.append(f"def part{group} : List (List ℕ) := [")
    for i in range(start,start+16):
        data=[vals[i-1][-1],*vals[i][80:]]
        src.append("  "+str(data)+("," if i<start+15 else "]"))
    src.extend([f"theorem ok{group} : part{group}.length = 16 ∧ ∀ r ∈ part{group}, good r := by",
                "  decide +kernel",""])
src.extend(["end Rebound.Data","#print axioms Rebound.Data.ok15",""])
p=here/"NightRecords.lean"
result="\n".join(src)
if "--verify" in sys.argv:
    if p.read_text(encoding="utf-8")!=result:
        raise ArithmeticError("Input extract changed")
else:
    p.write_bytes(result.encode("utf-8"))

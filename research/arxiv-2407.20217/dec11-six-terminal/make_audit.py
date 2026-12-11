"""Produce Lean literals and decidable checks from the enumerated profile histogram."""
from pathlib import Path
import json

base=Path(__file__).parent
rows=json.loads((base/"profiles.json").read_text(encoding="utf8"))
chunks=[rows[i:i+32] for i in range(0,len(rows),32)]
out=["import Reliability", "", "namespace SixTerminal", "", "set_option maxRecDepth 8192",
     "set_option maxHeartbeats 2000000", "",
     "/-- All distinct connected-subgraph profiles reported by the independent finite enumerations. -/",
     "def covered (p : Profile) : Bool := decide (Below p high ∨ Below p low)", ""]
for i,chunk in enumerate(chunks):
    literals=[f"  ⟨{','.join(map(str,row[:-1]))}⟩" for row in chunk]
    out.extend([f"def rows{i} : List Profile := [",",\n".join(literals)+"]",
                f"theorem check{i} : rows{i}.all covered = true := by decide", ""])
names=[f"rows{i}" for i in range(len(chunks))]
out.extend(["theorem record_count : "+" + ".join(n+".length" for n in names)+" = 927 := by decide",
            "", "inductive Recorded (p : Profile) : Prop where"])
for i,n in enumerate(names):
    out.append(f"  | block{i} (h : p ∈ {n})")
out.extend(["", "theorem record_dominated (p : Profile) (hp : Recorded p) : Below p high ∨ Below p low := by",
            "  cases hp with"])
for i,n in enumerate(names):
    out.append(f"  | block{i} h => exact of_decide_eq_true ((List.all_eq_true.mp check{i}) p h)")
out.extend(["", "theorem other_record_strict (a : Profile) (hm : Recorded a) (nh : a ≠ high) (nl : a ≠ low)",
            "    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :",
            "    reliability a p < max (reliability high p) (reliability low p) := by",
            "  rcases record_dominated a hm with h|h",
            "  · exact (strictly_dominated h nh hp hp').trans_le (le_max_left _ _)",
            "  · exact (strictly_dominated h nl hp hp').trans_le (le_max_right _ _)",
            "", "#print axioms group_by_size", "#print axioms crossing_classifies", "#print axioms record_count",
            "#print axioms record_dominated", "#print axioms other_record_strict", "end SixTerminal", ""])
(base/"ProfileAudit.lean").write_text("\n".join(out), encoding="utf8")

"""Assemble independently checked components into the two standalone step proofs."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
src = root.parent / "dec12-assignment"
steps = {
    "H1": ("AssignmentTable AssignmentExistence AssignNormalize AssignFlux AssignmentTranspose", """
  intro k m n hk km kn z hz
  intro tab L hl
  have a : Assignment.Table k m n z L := ⟨hl.1,hl.2.1,hl.2.2⟩
  have hswap : ‖z‖ < (n:ℝ)*m/k := by rwa [mul_comm (n:ℝ)]
  obtain ⟨T,b⟩ := Assignment.exists_table (z:=z) (m:=n) km
    (fun _ _ hi _ hji => OMA.R_arxiv_2602_07563_R1.rec_denom_ne_zero
      (by omega) kn km hi hji hswap)
  exact ⟨T,⟨b.start,b.off,b.diag⟩,a.transpose b km kn⟩"""),
    "H2": ("AssignmentTable AssignmentForcing AssignScalar AssignMass AssignRow AssignError "
           "AssignmentStability AssignmentBasis AssignmentExpand AssignmentCoeff AssignmentScale "
           "AssignmentTransform", """
  intro k m n hk km kn big z hz L init off diag
  have tab : Assignment.Table k m n z L := ⟨init,off,diag⟩
  exact tab.wide (by omega) km kn big hz"""),
}

def body(module):
    lines = (src/(module+".lean")).read_text(encoding="utf-8").splitlines()
    return "\n".join(line for line in lines if not line.startswith(("import ", "#print "))).strip()

for step, (modules, conclusion) in steps.items():
    parts = ["import OMAReductions.R_arxiv_2602_07563_R1_H3_R2",
             "-- Credit: @thomasharvey94\n-- Wästlund, arXiv:2602.07563, recursion (41)."]
    parts.extend(body(m) for m in modules.split())
    parts.append("theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2."+step+" := by"+conclusion)
    out = root/"proofs"/("arxiv-2602.07563.R1.H3.R2."+step+".lean")
    data = ("\n\n".join(parts)+"\n").encode()
    if "--check" in sys.argv:
        if data != out.read_bytes():
            raise SystemExit("Mismatched proof for "+step)
    else:
        out.parent.mkdir(exist_ok=True)
        out.write_bytes(data)
    print(out.name, len(data))

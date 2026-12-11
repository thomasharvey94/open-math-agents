"""Build the H3 step file entirely from the independently checked local proofs."""
import argparse
from pathlib import Path


root = Path(__file__).resolve().parent
modules = root.parent / "dec11-petersen-formal"
problem = "arxiv-2407.20217.R1.H3"


def section(filename, start, stop):
    source = (modules / filename).read_text(encoding="utf-8")
    begin = source.index(start)
    return source[begin:source.index(stop, begin)].strip()


def body(filename):
    lines = (modules / filename).read_text(encoding="utf-8").splitlines()
    return "\n".join(line for line in lines if not line.startswith(("import ", "#print "))).strip()


chunks = [
    "import OMAReductions.R_arxiv_2407_20217_R1",
    "-- Credit: @thomasharvey94",
    section("Construct.lean", "namespace OMA.", "theorem zero_eq"),
    section("Construct.lean", "/-- Paths through every interior relay", "def plannerLength"),
    "end PositiveChains\nend OMA.S_arxiv_2407_20217",
    body("ChainConnectivity.lean"),
    body("ChainCount.lean"),
    body("GroupFailures.lean"),
    body("ChainReliability.lean"),
    section("RankSix.lean", "namespace OMA.", "/-- Add one physical link"),
    "end OMA.S_arxiv_2407_20217.PositiveChains",
    """open OMA.S_arxiv_2407_20217 OMA.S_arxiv_2407_20217.PositiveChains in
theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H3 := by
  intro n x hpos hsum
  let v : RawVertex x ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [card_rawVertex x hpos, hsum, Nat.add_sub_cancel])
  let e : NewEdge x ≃ Fin (n+5) := Fintype.equivFinOfCardEq ((card_newEdge x).trans hsum)
  refine ⟨graphOfLabels x v e, connected_graphOfLabels x hpos v e, ?_⟩
  intro p
  rw [reliability_seven hpos v e]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [deletionCoefficient,KernelSurvives,Operating.AllReach]
  congr!""",
]
output = root / "proofs" / (problem + ".lean")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check",action="store_true",help="Compare the assembled bytes with the checked source")
args = parser.parse_args()
assembled = ("\n\n".join(chunks) + "\n").encode("utf-8")
if args.check:
    if output.read_bytes() != assembled:
        raise SystemExit("The assembled proof differs from the checked source.")
else:
    output.parent.mkdir(exist_ok=True)
    output.write_bytes(assembled)
print(f"{output.name}: {output.stat().st_size:,} UTF-8 bytes")

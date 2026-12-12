"""Build the H1 step file entirely from the independently checked local proofs."""
import argparse
from pathlib import Path


root = Path(__file__).resolve().parent
modules = root.parent / "dec11-petersen-formal"
problem = "arxiv-2407.20217.R1.H1"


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
    "/- Structural reduction of all-terminal reliability. See Landgren and Steif,\n   arXiv:2407.20217, sections 2 and 5. The label reconstruction is explicit. -/",
    section("Construct.lean", "namespace OMA.", "def graphOfLabels"),
    "end PositiveChains\nend OMA.S_arxiv_2407_20217",
    "namespace OMA.S_arxiv_2407_20217.PositiveChains.Operating",
    section("ChainConnectivity.lean","abbrev AllReach","private theorem reversePath"),
    "end OMA.S_arxiv_2407_20217.PositiveChains.Operating",
    section("RankSix.lean","namespace OMA.","theorem kernelSurvives_card_le"),
    "end OMA.S_arxiv_2407_20217.PositiveChains",
    "namespace OMA.S_arxiv_2407_20217.GeneralChains\nopen PositiveChains.Operating (AllReach)",
    section("GenericWeakReliability.lean","abbrev Kernel :=","variable (K : Kernel)")+"\nvariable (K : Kernel)",
    section("GenericWeakReliability.lean","def KernelSurvives","private def pad"),
    section("KernelBalance.lean","def ToleratesTwo","theorem low_coefficient"),
    "end OMA.S_arxiv_2407_20217.GeneralChains",
    *(body(m+".lean") for m in "ChainCount GroupFailures SpanningLinks MoveLink CutShift".split()),
    section("CutShiftOrder.lean","namespace OMA.","/-- In label order"),
    "end OMA.S_arxiv_2407_20217.CutShift",
    *(body(m+".lean") for m in "CutShiftComponents CutShiftCore CutShiftFailures CutShiftCompression CorePolynomial".split()),
    section("BridgeGain.lean","namespace OMA.","theorem bridge_independent")
        .replace(" SmallDominance.better G H ∧","")
        .replace("SmallDominance.better_of_state_inclusion _ _ preserve\n    ⟨_,gain,cut⟩,","")
        .replace("and dominates\nthe connected survivor counts.",".").replace("interval .","interval."),
    "end OMA.S_arxiv_2407_20217.Network",
    section("PhysicalPairs.lean","namespace OMA.","theorem robust_pairs").replace("Finset Balance","Finset"),
    "end OMA.S_arxiv_2407_20217.PairDesign",
    body("RegularCore.lean"), body("CubicCore.lean"),
    section("CubicProfile.lean","namespace OMA.","/-- When the pair optimum"),
    "end OMA.S_arxiv_2407_20217.CutShift",
    *(body(m+".lean") for m in "SplitChoice SplitStep CutBoundary SplitContract SplitWeight SplitTarget SplitInduction QuotientNet".split()),
    body("Distillation.lean").replace("⟨J,hJ,_,better⟩","⟨J,hJ,better⟩"),
    *(body(m+".lean") for m in "Trail PathTrail JoinPaths LiftPackage LiftDegree LiftArms LiftCover NetworkH1".split()),
    """open OMA.S_arxiv_2407_20217 OMA.S_arxiv_2407_20217.CutShift in
theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H1 := by
  intro n hn G conn
  rcases finish_h1 hn conn (fun h => h.routed) with improve|⟨K,x,regular,size,poly,labels⟩
  · exact Or.inl improve
  refine Or.inr ⟨K,x,⟨regular.1,regular.2⟩,size,?_,labels⟩
  intro p
  rw [poly p]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [GeneralChains.deletionCoefficient,GeneralChains.KernelSurvives,
    PositiveChains.Operating.AllReach]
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

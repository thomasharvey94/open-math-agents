import Contract
import TriangleTypes
import TriangleRelabel

namespace OMA.S_arxiv_2407_20217.ForestContractions.Small

private def zeroMasks : List (List ℕ) := [[1519], [18855], [17191], [235], [16485], [549], [101], [8321], [8193], [1]]
private def labels : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 1, 2, 1, 2, 2, 1], [0, 0, 0, 1, 1, 2, 3, 2, 3, 2], [0, 0, 1, 1, 2, 3, 4, 3, 4, 2], [0, 0, 1, 1, 2, 3, 4, 3, 5, 4], [0, 0, 1, 1, 2, 3, 4, 3, 4, 5], [0, 0, 1, 2, 3, 4, 5, 6, 2, 6], [0, 0, 1, 2, 3, 4, 5, 6, 2, 7], [0, 0, 1, 2, 3, 4, 5, 6, 7, 8]]
private def parents : List (List ℕ) := [[0, 0, 1, 2, 3, 0, 8, 5, 5, 7], [0, 0, 1, 2, 4, 7, 1, 9, 5, 4], [0, 0, 1, 2, 4, 5, 9, 5, 5, 4], [0, 0, 1, 3, 3, 5, 6, 5, 6, 7], [0, 0, 2, 2, 4, 5, 6, 5, 6, 4], [0, 0, 2, 2, 4, 5, 6, 5, 8, 6], [0, 0, 2, 2, 4, 5, 6, 5, 6, 9], [0, 0, 2, 3, 4, 5, 6, 7, 3, 7], [0, 0, 2, 3, 4, 5, 6, 7, 3, 9], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9]]
private def upEdges : List (List ℕ) := [[0, 0, 1, 2, 3, 10, 6, 5, 8, 7], [0, 0, 1, 2, 0, 5, 11, 7, 8, 14], [0, 0, 1, 2, 0, 0, 9, 5, 8, 14], [0, 0, 1, 0, 3, 0, 0, 5, 6, 7], [0, 0, 0, 2, 0, 0, 0, 5, 6, 14], [0, 0, 0, 2, 0, 0, 0, 5, 0, 9], [0, 0, 0, 2, 0, 0, 0, 5, 6, 0], [0, 0, 0, 0, 0, 0, 0, 0, 13, 7], [0, 0, 0, 0, 0, 0, 0, 0, 13, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def depths : List (List ℕ) := [[0, 1, 2, 3, 4, 1, 3, 2, 2, 3], [0, 1, 2, 3, 0, 3, 2, 2, 4, 1], [0, 1, 2, 3, 0, 0, 2, 1, 1, 1], [0, 1, 2, 0, 1, 0, 0, 1, 1, 2], [0, 1, 0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
private def sides : List (List ℕ) := [[993, 995, 999, 1007, 0, 383, 64, 511, 320, 0, 31, 0, 0, 0, 0], [1, 67, 71, 0, 0, 288, 0, 416, 256, 0, 0, 15, 0, 0, 16], [1, 3, 7, 0, 0, 288, 0, 0, 256, 528, 0, 0, 0, 0, 16], [1, 3, 0, 8, 0, 32, 64, 160, 0, 0, 0, 0, 0, 0, 0], [1, 0, 4, 0, 0, 32, 64, 0, 0, 0, 0, 0, 0, 0, 16], [1, 0, 4, 0, 0, 32, 0, 0, 0, 512, 0, 0, 0, 0, 0], [1, 0, 4, 0, 0, 32, 64, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 8, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def sites (k : Fin 10) : ℕ := 1 + (if k.val ≤ 5 then k.val else k.val-1)
private def datum (table : List (List ℕ)) (k : Fin 10) (i : ℕ) : ℕ :=
  (table.getD k.val []).getD i 0
private def vi (v : PetersenVertex) : ℕ := (if v.1 then 5 else 0) + v.2.val
private def ei (e : PetersenEdge) : ℕ := 5*e.1.val + e.2.val
private def vertex (v : ℕ) : PetersenVertex := (decide (v ≥ 5), (v : ZMod 5))
private def edge (e : ℕ) : PetersenEdge := (Fin.ofNat 3 (e/5),(e : ZMod 5))
def len (k : Fin 10) (e : PetersenEdge) : ℕ :=
  if (datum zeroMasks k 0).testBit (ei e) then 0 else 1
private def label (k : Fin 10) (a : PetersenVertex) : Fin (sites k) :=
  ⟨datum labels k (vi a) % sites k, Nat.mod_lt _ (by unfold sites; omega)⟩
private def parent (k : Fin 10) (a : PetersenVertex) := vertex (datum parents k (vi a))
private def up (k : Fin 10) (a : PetersenVertex) := edge (datum upEdges k (vi a))
private def dep (k : Fin 10) (a : PetersenVertex) := datum depths k (vi a)
private def side (k : Fin 10) (e : PetersenEdge) (a : PetersenVertex) :=
  (datum sides k (ei e)).testBit (vi a)

private def checks (k : Fin 10) : Prop :=
  (∀ e, len k e ≤ 1) ∧
  (∀ e, len k e = 0 → label k (petersenEdge e).1 = label k (petersenEdge e).2) ∧
  (∀ a, 0 < dep k a → dep k (parent k a) < dep k a ∧ label k (parent k a) = label k a ∧
    len k (up k a) = 0 ∧ Endpoints (petersenEdge (up k a)) a (parent k a)) ∧
  (∀ a b, dep k a = 0 → dep k b = 0 → label k a = label k b → a = b) ∧
  (∀ e, len k e = 0 → side k e (petersenEdge e).1 ≠ side k e (petersenEdge e).2) ∧
  (∀ e f, len k e = 0 → len k f = 0 → f ≠ e →
    side k e (petersenEdge f).1 = side k e (petersenEdge f).2) ∧
  (∀ i, ∃ a, label k a = i) ∧ Fintype.card (NewEdge (len k)) = sites k+5

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : ∀ k : Fin 10, checks k := by
  intro k
  unfold checks Endpoints
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals revert k; decide

noncomputable def template (k : Fin 10) : MultiGraph (sites k) (sites k+5) :=
  forestGraph (label k) (checked k).2.2.2.2.2.2.2

/-- All ten optimal contraction templates used in the nine small budgets admit
the precise upstream balanced-weak-subdivision witness. The separate enumeration
compares their reliability to that of all other graphs. -/
theorem small_fixed (k : Fin 10) : HasLengths (template k) (len k) := by
  obtain ⟨bounded, preserves, climbs, roots, crossing, closed, onto, size⟩ := checked k
  let t : Trees (len k) (label k) :=
    ⟨parent k,up k,dep k,side k,preserves,climbs,roots,crossing,closed⟩
  exact forestGraph_fixed bounded t onto size

theorem small_witness (k : Fin 10) : BalancedWeakSubdivision (template k) :=
  ⟨len k,small_fixed k⟩

/-- Full one-terminal case of the upstream conjecture, with arbitrary link labels. -/
theorem one_terminal (G : MultiGraph 1 6) : BalancedWeakSubdivision G := by
  have h : G = template 0 := Subsingleton.elim _ _
  rw [h]
  exact small_witness 0

theorem two_terminal_candidate :
    ∃ H : MultiGraph 2 7, BalancedWeakSubdivision H ∧ ∀ i, (H i).1 ≠ (H i).2 := by
  refine ⟨template 1,small_witness 1,?_⟩
  have allCross : ∀ e : PetersenEdge, len 1 e = 1 →
      label 1 (petersenEdge e).1 ≠ label 1 (petersenEdge e).2 := by decide
  intro i
  let size := (checked (1 : Fin 10)).2.2.2.2.2.2.2
  let j : NewEdge (len 1) := (Fintype.equivFinOfCardEq size).symm i
  have pos := j.2.isLt
  exact allCross j.1 (by have := (checked (1 : Fin 10)).1 j.1; omega)

private def originalBundle {n : ℕ} {l : PetersenEdge → ℕ} (labels : PetersenVertex → Fin n)
    (a b : Fin n) : Finset (NewEdge l) :=
  Finset.univ.filter fun j =>
    let x := labels (petersenEdge j.1).1
    let y := labels (petersenEdge j.1).2
    decide ((x,y) = (a,b) ∨ (x,y) = (b,a))

private theorem forest_bundle {m : ℕ} {l : PetersenEdge → ℕ} (lab : PetersenVertex → Fin 3)
    (size : Fintype.card (NewEdge l) = m) (a b : Fin 3) :
    (ThreeSites.bundle (forestGraph lab size) a b).card =
      (originalBundle (l:=l) lab a b).card := by
  let e : NewEdge l ≃ Fin m := Fintype.equivFinOfCardEq size
  have data : (originalBundle (l:=l) lab a b).map e.toEmbedding =
      ThreeSites.bundle (forestGraph lab size) a b := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [ThreeSites.bundle,originalBundle,forestGraph,e]
  rw [← data,Finset.card_map]

def templateMultiplicity (k : Fin 10) (a b : Fin (sites k)) : ℕ :=
  (originalBundle (l:=len k) (label k) a b).card

theorem template_endpointCount (k : Fin 10) (a b : Fin (sites k)) :
    MultiGraphRelabel.endpointCount (template k) a b = templateMultiplicity k a b := by
  classical
  let size := (checked k).2.2.2.2.2.2.2
  let e : NewEdge (len k) ≃ Fin (sites k+5) := Fintype.equivFinOfCardEq size
  have image : (originalBundle (l:=len k) (label k) a b).map e.toEmbedding =
      Finset.univ.filter (fun i => Endpoints (template k i) a b) := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [originalBundle,Endpoints,template,forestGraph,e]
  unfold MultiGraphRelabel.endpointCount templateMultiplicity
  rw [← image,Finset.card_map]

theorem three_terminal_candidate :
    ∃ H : MultiGraph 3 8, BalancedWeakSubdivision H ∧ ThreeSites.BundleSizes H := by
  refine ⟨template 2,small_witness 2,?_⟩
  let lab : PetersenVertex → Fin 3 := label 2
  let sz : Fintype.card (NewEdge (len 2)) = 8 := (checked (2 : Fin 10)).2.2.2.2.2.2.2
  change ThreeSites.BundleSizes (forestGraph lab sz)
  unfold ThreeSites.BundleSizes
  dsimp only
  rw [forest_bundle lab sz 0 1,forest_bundle lab sz 0 2,forest_bundle lab sz 1 2]
  decide

end OMA.S_arxiv_2407_20217.ForestContractions.Small

#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.small_witness
#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.one_terminal

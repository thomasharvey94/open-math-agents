import CutShift
import MoveLink

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network

variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m} {S : Finset (Fin m)}

theorem PairCut.nonloop (cut : PairCut G e f) : (G e).1 ≠ (G e).2 :=
  fun eq => cut.first (congrArg cut.side eq)

theorem avoids (ne : (G e).1 ≠ (G e).2) (x : Fin n) : collapse G e x ≠ (G e).1 := by
  by_cases h : x = (G e).1 <;> simp [collapse,h,ne.symm]

/-- After the move, the first endpoint of e is a site incident exactly to e and f. -/
theorem midpoint (ne : (G e).1 ≠ (G e).2) (i : Fin m) :
    ((move G e f i).1 = (G e).1 ↔ i = e ∨ i = f) ∧ (move G e f i).2 ≠ (G e).1 := by
  unfold move
  split_ifs <;> simp_all [avoids ne]

def PairCut.moved (cut : PairCut G e f) : PairCut (move G e f) e f where
  distinct := cut.distinct
  side := fun x => decide (x = (G e).1)
  first := by simp [move,avoids cut.nonloop]
  second := by simp [move,cut.distinct.symm,avoids cut.nonloop]
  internal := by
    intro i he hf
    simp [move,he,hf,avoids cut.nonloop]

/-- Whenever the contracted edge is present, pull a two-coloring of G back
to the subdivided network. Label the new midpoint like f's first endpoint. -/
theorem of_move_connected (ne : (G e).1 ≠ (G e).2) (he : e ∈ S)
    (conn : ConnectedWith (move G e f) S) : ConnectedWith G S := by
  rw [connected_iff] at conn ⊢
  intro c respects x y
  let d (z : Fin n) := if z = (G e).1 then c (G f).1 else c z
  have same (z : Fin n) : d (collapse G e z) = c z := by
    unfold d
    rw [if_neg (avoids ne z)]
    by_cases hz : z = (G e).1
    · subst z; simp [collapse,respects e he]
    · simp [collapse,hz]
  have lifts : Respects (move G e f) S d := by
    intro i hi
    unfold move
    split_ifs with ie iff
    · change d (G e).1 = d (collapse G e (G f).1)
      rw [same]; simp [d]
    · subst i
      change d (G e).1 = d (collapse G e (G f).2)
      rw [same]; simpa [d] using respects f hi
    · exact (same (G i).1).trans ((respects i hi).trans (same (G i).2).symm)
  rw [← same x,← same y]
  exact conn d lifts _ _

theorem move_connected_iff (ne : (G e).1 ≠ (G e).2) (distinct : e ≠ f) (he : e ∈ S) :
    ConnectedWith G S ↔ ConnectedWith (move G e f) S :=
  ⟨move_connected distinct he,of_move_connected ne he⟩

/-- Contracting e and subdividing f has identical all-terminal operating
states whenever the two named links alone cross a common cut. -/
theorem consolidate (cut : PairCut G e f) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ConnectedWith (move G e f) S := by
  have first (T : Finset (Fin m)) (he : e ∈ T) :
      ConnectedWith G T ↔ ConnectedWith (move G e f) T :=
    move_connected_iff cut.nonloop cut.distinct he
  by_cases he : e ∈ S
  · exact first S he
  by_cases hf : f ∈ S
  · have left : e ∉ S.erase f := fun h => he (mem_erase.mp h).2
    have right := notMem_erase f S
    have old := crossing_iff cut left right
    have new := crossing_iff cut.moved left right
    rw [insert_erase hf] at old new
    exact old.symm.trans ((first _ (mem_insert_self _ _)).trans new)
  · exact iff_of_false (cannot_drop_both cut he hf) (cannot_drop_both cut.moved he hf)

theorem reliability_eq (cut : PairCut G e f) (p : ℝ) :
    reliability G p = reliability (move G e f) p := by
  classical
  unfold reliability
  apply sum_congr rfl
  intro S _
  exact if_congr (consolidate cut S) rfl rfl

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.consolidate
#print axioms OMA.S_arxiv_2407_20217.CutShift.reliability_eq

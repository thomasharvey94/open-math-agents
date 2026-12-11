import BridgeGain
import CutShiftMove

namespace OMA.S_arxiv_2407_20217.Network
open Finset CutShift
variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m} {S : Finset (Fin m)}

theorem Bridge.nonloop (cut : Bridge G e) (conn : ConnectedWith G univ) : (G e).1 ≠ (G e).2 := by
  intro eq
  apply cut
  rw [connected_iff]
  intro c respects
  apply (connected_iff G univ).mp conn c
  intro i _
  by_cases hi : i = e
  · subst i; rw [eq]
  · exact respects i (mem_erase.mpr ⟨hi,mem_univ _⟩)

def midpointCut (G : MultiGraph n m) (e f : Fin m) (ne : (G e).1 ≠ (G e).2) (distinct : e ≠ f) :
    PairCut (move G e f) e f where
  distinct := distinct
  side := fun x => decide (x = (G e).1)
  first := by simp [move,avoids ne]
  second := by simp [move,distinct.symm,avoids ne]
  internal := by
    intro i he hf
    simp [move,he,hf,avoids ne]

/-- With the former bridge down, the moved network succeeds precisely when
f is up and the old network works after exchanging the states of e and f. -/
theorem when_bridge_down (ne : (G e).1 ≠ (G e).2) (distinct : e ≠ f) (he : e ∉ S) :
    ConnectedWith (move G e f) S ↔ f ∈ S ∧ ConnectedWith G (insert e (S.erase f)) := by
  have cut := midpointCut G e f ne distinct
  by_cases hf : f ∈ S
  · have other : e ∉ S.erase f := fun h => he (mem_erase.mp h).2
    have exchange := crossing_iff cut other (notMem_erase f S)
    rw [insert_erase hf] at exchange
    rw [← exchange,and_iff_right hf]
    exact (move_connected_iff ne distinct (mem_insert_self _ _)).symm
  · exact iff_of_false (cannot_drop_both cut he hf) (fun h => hf h.1)

/-- The shifted design repairs exactly the following configurations, even for
an arbitrary joint distribution of labeled link states. -/
theorem rescued (conn : ConnectedWith G univ) (cut : Bridge G e) (distinct : e ≠ f) :
    (ConnectedWith (move G e f) S ∧ ¬ConnectedWith G S) ↔
    e ∉ S ∧ f ∈ S ∧ ConnectedWith G (insert e (S.erase f)) := by
  by_cases he : e ∈ S
  · rw [← move_connected_iff (cut.nonloop conn) distinct he]
    simp [he]
  · rw [when_bridge_down (cut.nonloop conn) distinct he]
    have fails : ¬ConnectedWith G S := fun h => he (cut.required h)
    simp [fails,he]

/-- Every bridge can be removed without introducing any new bridge. -/
theorem no_new_bridges (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f)) (i : Fin m)
    (hc : Bridge (move G e f) i) : Bridge G i ∧ i ≠ e := by
  obtain ⟨preserved,worked⟩ := bridge_states cut spare
  exact ⟨fun h => hc (preserved _ h),fun eq => hc (eq.symm ▸ worked)⟩

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.rescued

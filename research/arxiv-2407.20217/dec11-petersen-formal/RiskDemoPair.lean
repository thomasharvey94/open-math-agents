import RiskDemoGraph

namespace OMA.S_arxiv_2407_20217.Risk.Demo
open Finset Network

set_option maxHeartbeats 1200000

/-- If ES and NS survive, North, East and South communicate during work
on NE. West can still use WN or EW. If neither survives, West is also
isolated during work on SW. -/
private theorem cheap (S : Scenario 8) (sub : S ⊆ ({3,6} : Scenario 8)ᶜ) :
    ¬excess links {0} {2} hits S := by
  rintro ⟨lost,works⟩
  have core : ({1,4} : Finset (Fin 6)) ⊆ up {0} hits S := by
    have keep : ({1,4} : Finset (Fin 6)) ⊆ up {0} hits ({3,6} : Scenario 8)ᶜ := by
      decide +kernel
    exact keep.trans (compl_subset_compl.mpr (union_subset_union (Subset.refl _)
      (biUnion_subset_biUnion_of_subset_left hits sub)))
  by_cases wn : 3 ∈ up {0} hits S
  · apply lost
    apply extend_connected (insert_subset wn core)
    apply connected 0
    unfold rooted step Endpoints
    decide +kernel
  by_cases ew : 5 ∈ up {0} hits S
  · apply lost
    apply extend_connected (insert_subset ew core)
    apply connected 1
    unfold rooted step Endpoints
    decide +kernel
  have retain (i : Fin 6) (ne : i ≠ 0) (hi : i ∈ up {2} hits S) :
      i ∈ up {0} hits S := by
    simp only [up,mem_compl,mem_union,mem_singleton,not_or] at hi ⊢
    exact ⟨ne,hi.2⟩
  apply cut (A := {2}) (S := S) {3} (by decide +kernel) _ works
  intro i hi
  fin_cases i
  · decide +kernel
  · decide +kernel
  · simp [up] at hi
  · exact (wn (retain 3 (by decide) hi)).elim
  · decide +kernel
  · exact (ew (retain 5 (by decide) hi)).elim

private theorem rows : ∀ j : Fin 2,
    excess links {0} {2} hits (![({3,7} : Scenario 8),{5,6}] j) := by
  intro j
  fin_cases j <;> constructor
  · apply cut {1} <;> decide +kernel
  · apply connected 0
    unfold rooted step Endpoints
    decide +kernel
  · apply cut {0} <;> decide +kernel
  · apply connected 1
    unfold rooted step Endpoints
    decide +kernel

/-- The greatest increase in outage probability for work on NE versus
work on SW is two in ten thousand, as in maintenance-comparisons.json. -/
theorem NE_vs_SW :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧
      loss (outage links {0} hits) p - loss (outage links {2} hits) p = x}
      (2 / 10000) := by
  have safe : ConnectedWith links (up {2} hits ∅) := by
    apply connected 0
    unfold rooted step Endpoints
    decide +kernel
  obtain ⟨hc,hw,matchCost,result⟩ := certificate {3,6} ![{3,7},{5,6}] ![1,1] 2
    cheap rows (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num,← result]
  exact worst_pair safe hc hw matchCost

end OMA.S_arxiv_2407_20217.Risk.Demo

#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.NE_vs_SW

import SixMultiInitial
import SixMultiTransitions
import SixMultiEnumerated
import SixMultiExtras
import FiveTerminal

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple Finset

private def pairOf : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private theorem ends_of_kind :
    ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → ∀ a b : Fin 6, Endpoints p a b → Endpoints (pairOf (kind p)) a b := by
  unfold Endpoints
  decide +kernel

theorem support_lower {G : Network} (loopless : Loopless G) {S : State} (ok : ConnectedWith G S) :
    5 ≤ (support G).card := by
  have enough := PositiveChains.card_vertices_le_operating_edges (support G) pairOf (by
    intro a b
    have path := ok a b
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨e,_,h⟩ := step
      exact ih.tail ⟨kind (G e),(mem_support _ _).mpr ⟨e,rfl⟩,ends_of_kind _ (loopless e) _ _ h⟩)
  rw [Fintype.card_fin] at enough
  omega

private theorem few_zero {G : Network} (loopless : Loopless G) (few : (support G).card < 5) (k : ℕ) :
    ThreeSites.count G k = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S h
  exact few.not_ge (support_lower loopless (mem_filter.mp h).2)

/-- Uniform survivor bounds whenever at least one unordered pair is repeated. -/
theorem parallel_bounds {G : Network} (loopless : Loopless G) (parallel : (support G).card < 11) :
    Bounds G := by
  by_cases few : (support G).card < 5
  · simp [Bounds,few_zero loopless few]
  have cases : (support G).card = 5 ∨ (support G).card = 6 ∨ (support G).card = 7 ∨
      (support G).card = 8 ∨ (support G).card = 9 ∨ (support G).card = 10 := by omega
  rcases cases with h|h|h|h|h|h
  · exact certified complete_5 (fun s => represents_of_check (initial_5 s)) bound_5 G loopless h
  · exact certified complete_6 (fun s => represents_of_check (initial_6 s)) bound_6 G loopless h
  · exact certified complete_7 (fun s => represents_of_check (initial_7 s)) bound_7 G loopless h
  · exact certified complete_8 (fun s => represents_of_check (initial_8 s)) bound_8 G loopless h
  · exact certified complete_9 (fun s => represents_of_check (initial_9 s)) bound_9 G loopless h
  · exact ten_bounds loopless h

/-- Coefficientwise H4 for all six-site networks, including loops and repeated links. -/
theorem dominance (G : Network) (conn : ConnectedWith G univ) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H univ ∧ SmallDominance.better G H := by
  by_cases dense : Loopless G → 10 ≤ (support G).card
  · exact dense_h4 G conn dense
  · push Not at dense
    exact Or.inr ⟨rep 8,rep_connected 8,improvement (parallel_bounds dense.1 (by omega))⟩

theorem better_strict {G H : Network} (h : SmallDominance.better G H) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    reliability G p < reliability H p := by
  obtain ⟨weak,k,hk,strict⟩ := h
  rw [ThreeSites.reliability_by_surviving_count,ThreeSites.reliability_by_surviving_count]
  apply sum_lt_sum
  · intro i hi
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast weak i (by omega)) (by positivity)
  · exact ⟨k,mem_range.mpr (by omega),mul_lt_mul_of_pos_right (by exact_mod_cast strict) (by positivity)⟩

theorem six_terminal : ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph 6 (6+5), ConnectedWith G univ →
      (∀ H : MultiGraph 6 (6+5), ConnectedWith H univ →
        reliability H p ≤ reliability G p) → BalancedWeakSubdivision G := by
  intro p hp hp' G conn best
  rcases dominance G conn with balanced|⟨H,ok,strict⟩
  · exact balanced
  · exact ((best H ok).not_gt (better_strict strict hp hp')).elim

end OMA.S_arxiv_2407_20217.SixMulti

namespace OMA.S_arxiv_2407_20217.SmallDominance

open Classical in
theorem h4_through_six :
    ∀ n, 1 ≤ n → n ≤ 6 → ∀ G : MultiGraph n (n+5), ConnectedWith G Finset.univ →
      let c (J : MultiGraph n (n+5)) (k : ℕ) :=
        ((Finset.univ : Finset (Fin (n+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card
      BalancedWeakSubdivision G ∨ ∃ J : MultiGraph n (n+5), ConnectedWith J Finset.univ ∧
        (∀ k ≤ n+5, c G k ≤ c J k) ∧ ∃ k ≤ n+5, c G k < c J k := by
  classical
  intro n hn upper G conn
  by_cases small : n ≤ 5
  · exact h4_through_five n hn small G conn
  have eqn : n = 6 := by omega
  subst n
  have eq (J : MultiGraph 6 (6+5)) (k : ℕ) :
      ((Finset.univ : Finset (Fin (6+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card =
        ThreeSites.count J k := by
    unfold ThreeSites.count
    congr 1
    ext S
    simp
  simp only [eq]
  exact SixMulti.dominance G conn

end OMA.S_arxiv_2407_20217.SmallDominance

#print axioms OMA.S_arxiv_2407_20217.SixMulti.parallel_bounds
#print axioms OMA.S_arxiv_2407_20217.SixMulti.six_terminal
#print axioms OMA.S_arxiv_2407_20217.SmallDominance.h4_through_six


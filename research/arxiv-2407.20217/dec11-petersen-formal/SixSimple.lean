import SixSimpleRelabel
import SixSimpleWinners
import SmallDominance
import SixSwitch

namespace OMA.S_arxiv_2407_20217.SixSimple
open ForestContractions.Small Finset

/-- Excluding the two balanced shapes, a single fixed design dominates at all
survivor counts and improves strictly at five surviving links. -/
theorem two_or_improve (G : MultiGraph 6 11) (simple : Simple G) :
    Nonempty (MultiGraphRelabel (rep 6) G) ∨ Nonempty (MultiGraphRelabel (rep 8) G) ∨
    ((∀ k ≤ 11, ThreeSites.count G k ≤ ThreeSites.count (rep 8) k) ∧
      ThreeSites.count G 5 < ThreeSites.count (rep 8) 5) := by
  obtain ⟨s,⟨r⟩⟩ := classify G simple
  by_cases h : s = 6
  · subst s; exact Or.inl ⟨r⟩
  by_cases h' : s = 8
  · subst s; exact Or.inr (Or.inl ⟨r⟩)
  obtain ⟨weak,strict⟩ := nonwinner s h h'
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · intro k hk; rw [← r.survivorCount_eq]; exact weak k hk
  · rw [← r.survivorCount_eq]; exact strict

theorem simple_dominance (G : MultiGraph 6 11) (simple : Simple G) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H univ ∧ SmallDominance.better G H := by
  rcases two_or_improve G simple with first|second|⟨weak,strict⟩
  · obtain ⟨r⟩ := first
    exact Or.inl (r.balancedWeakSubdivision_iff.mp low_balanced)
  · obtain ⟨r⟩ := second
    exact Or.inl (r.balancedWeakSubdivision_iff.mp high_balanced)
  · exact Or.inr ⟨rep 8,rep_connected 8,weak,5,by decide,strict⟩

open Classical in
/-- H4 restricted to six sites and eleven distinct, nonloop physical links. -/
theorem h4_six_simple (G : MultiGraph 6 11) (simple : Simple G) :
    let c (J : MultiGraph 6 11) (k : ℕ) :=
      ((univ : Finset (Fin 11)).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card
    BalancedWeakSubdivision G ∨ ∃ J : MultiGraph 6 11, ConnectedWith J univ ∧
      (∀ k ≤ 11, c G k ≤ c J k) ∧ ∃ k ≤ 11, c G k < c J k := by
  have eq (J : MultiGraph 6 11) (k : ℕ) :
      ((univ : Finset (Fin 11)).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card =
        ThreeSites.count J k := by
    unfold ThreeSites.count
    congr 1
    ext S
    simp
  simp only [eq]
  exact simple_dominance G simple

/-- The best achievable reliability over all simple designs, including ties. -/
theorem optimum (G : MultiGraph 6 11) (simple : Simple G) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    reliability G p ≤ max (reliability (rep 6) p) (reliability (rep 8) p) := by
  rcases two_or_improve G simple with first|second|⟨weak,strict⟩
  · obtain ⟨r⟩ := first
    rw [← r.reliability_eq]; exact le_max_left _ _
  · obtain ⟨r⟩ := second
    rw [← r.reliability_eq]; exact le_max_right _ _
  · apply le_trans _ (le_max_right _ _)
    rw [ThreeSites.reliability_by_surviving_count,ThreeSites.reliability_by_surviving_count]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast weak i (by omega)) (by positivity)

/-- Choose shape 6 below the crossing, shape 8 above, and either at equality. -/
theorem optimal_design (G : MultiGraph 6 11) (simple : Simple G) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (p ≤ SixTerminal.crossing → reliability G p ≤ reliability (rep 6) p) ∧
    (SixTerminal.crossing ≤ p → reliability G p ≤ reliability (rep 8) p) := by
  obtain ⟨a⟩ := low_relabel
  obtain ⟨b⟩ := high_relabel
  obtain ⟨lo,eq,hi⟩ := six_site_switch hp hp'
  have bound := optimum G simple hp hp'
  rw [a.reliability_eq,b.reliability_eq] at bound ⊢
  constructor
  · intro h
    apply bound.trans
    exact max_le le_rfl (h.lt_or_eq.elim (fun t => (lo.mpr t).le) (fun t => (eq.mpr t).le))
  · intro h
    apply bound.trans
    exact max_le (h.lt_or_eq.elim (fun t => (hi.mpr t).le) (fun t => (eq.mpr t.symm).ge)) le_rfl

end OMA.S_arxiv_2407_20217.SixSimple

#print axioms OMA.S_arxiv_2407_20217.SixSimple.h4_six_simple
#print axioms OMA.S_arxiv_2407_20217.SixSimple.optimal_design


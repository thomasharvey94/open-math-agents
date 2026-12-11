import FiveOptimal
import SmallDominance

namespace OMA.S_arxiv_2407_20217.FiveSites

/-- Optimal ten-link networks on five terminals have exactly one link per pair. -/
theorem optimal_completePattern (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (G : MultiGraph 5 10) (best : ∀ H : MultiGraph 5 10,
      ConnectedWith H Finset.univ → reliability H p ≤ reliability G p) :
    completePattern G := by
  by_contra bad
  obtain ⟨H,hc,hle,hlt⟩ := five_witness G bad
  apply (best H hc).not_gt
  rw [ThreeSites.reliability_by_surviving_count,ThreeSites.reliability_by_surviving_count]
  apply Finset.sum_lt_sum
  · intro k hk
    have hkr := Finset.mem_range.mp hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle k (by omega)) (by positivity)
  · exact ⟨4,by decide,mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by positivity)⟩

theorem five_terminal : ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph 5 (5+5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph 5 (5+5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) → BalancedWeakSubdivision G := by
  intro p hp hp' G _ best
  exact balanced_of_completePattern (optimal_completePattern p hp hp' G best)

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.five_terminal

namespace OMA.S_arxiv_2407_20217.SmallDominance

open Classical in
theorem h4_through_five :
    ∀ n, 1 ≤ n → n ≤ 5 → ∀ G : MultiGraph n (n+5), ConnectedWith G Finset.univ →
      let c (J : MultiGraph n (n+5)) (k : ℕ) :=
        ((Finset.univ : Finset (Fin (n+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card
      BalancedWeakSubdivision G ∨ ∃ J : MultiGraph n (n+5), ConnectedWith J Finset.univ ∧
        (∀ k ≤ n+5, c G k ≤ c J k) ∧ ∃ k ≤ n+5, c G k < c J k := by
  classical
  intro n hn upper G conn
  by_cases small : n ≤ 4
  · exact h4_through_four n hn small G conn
  have eqn : n = 5 := by omega
  subst n
  by_cases complete : FiveSites.completePattern G
  · exact Or.inl (FiveSites.balanced_of_completePattern complete)
  obtain ⟨H,hc,weak,strict⟩ := FiveSites.five_witness G complete
  have eq (J : MultiGraph 5 (5+5)) (k : ℕ) :
      ((Finset.univ : Finset (Fin (5+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card =
        ThreeSites.count J k := by
    unfold ThreeSites.count
    congr 1
    ext S
    simp
  simp only [eq]
  exact Or.inr ⟨H,hc,weak,4,by decide,strict⟩

end OMA.S_arxiv_2407_20217.SmallDominance

#print axioms OMA.S_arxiv_2407_20217.SmallDominance.h4_through_five

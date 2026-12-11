import ThreeSites

namespace OMA.S_arxiv_2407_20217

open Classical in
/-- All states with k working physical links split total mass u(k) uniformly. -/
noncomputable def survivorAvailability {n m} (G : MultiGraph n m) (u : ℕ → ℝ) :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    if ConnectedWith G S then u S.card / (m.choose S.card : ℝ) else 0

theorem survivor_mass_by_size {n m} (G : MultiGraph n m) (u : ℕ → ℝ) :
    survivorAvailability G u = ∑ k ∈ Finset.range (m+1),
      (ThreeSites.count G k : ℝ) * (u k / (m.choose k : ℝ)) := by
  classical
  unfold survivorAvailability
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  let F := (Finset.univ : Finset (Fin m)).powersetCard k
  calc
    _ = ∑ S ∈ F, if ConnectedWith G S then u k / (m.choose k : ℝ) else 0 :=
      Finset.sum_congr rfl (fun S hs => by rw [(Finset.mem_powersetCard.mp hs).2])
    _ = _ := by rw [← Finset.sum_filter]; simp [ThreeSites.count,F]

theorem survivor_mass_dominance {n m} (G H : MultiGraph n m) (u : ℕ → ℝ)
    (mass : ∀ k ≤ m, 0 ≤ u k) (weak : ∀ k ≤ m, ThreeSites.count G k ≤ ThreeSites.count H k) :
    survivorAvailability G u ≤ survivorAvailability H u := by
  rw [survivor_mass_by_size,survivor_mass_by_size]
  apply Finset.sum_le_sum
  intro k hk
  have bound : k ≤ m := by have := Finset.mem_range.mp hk; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast weak k bound) (div_nonneg (mass k bound) (by positivity))

theorem survivor_mass_strict {n m} (G H : MultiGraph n m) (u : ℕ → ℝ)
    (mass : ∀ k ≤ m, 0 ≤ u k) (weak : ∀ k ≤ m, ThreeSites.count G k ≤ ThreeSites.count H k)
    (j : ℕ) (hj : j ≤ m) (positive : 0 < u j) (strict : ThreeSites.count G j < ThreeSites.count H j) :
    survivorAvailability G u < survivorAvailability H u := by
  rw [survivor_mass_by_size,survivor_mass_by_size]
  apply Finset.sum_lt_sum
  · intro k hk
    have bound : k ≤ m := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast weak k bound) (div_nonneg (mass k bound) (by positivity))
  · refine ⟨j,Finset.mem_range.mpr (by omega),mul_lt_mul_of_pos_right (by exact_mod_cast strict) ?_⟩
    exact div_pos positive (by exact_mod_cast Nat.choose_pos hj)

end OMA.S_arxiv_2407_20217

import GenericWeakReliability
import Balance

namespace OMA.S_arxiv_2407_20217.GeneralChains

/-- The corridor graph remains connected after losing any two of its fifteen edges. -/
def ToleratesTwo (K : Kernel) := ∀ S : Finset PetersenEdge, S.card ≤ 2 → KernelSurvives K S

theorem low_coefficient {K : Kernel} (survives : ToleratesTwo K) (x : PetersenEdge → ℕ)
    {k : ℕ} (hk : k ≤ 2) :
    deletionCoefficient K x k = ∑ S ∈ (Finset.univ : Finset PetersenEdge).powersetCard k, ∏ e ∈ S, x e := by
  classical
  unfold deletionCoefficient
  rw [Finset.filter_eq_self.mpr]
  exact fun S hS => survives S ((Finset.mem_powersetCard.mp hS).2 ▸ hk)

theorem first_coefficients {K : Kernel} (survives : ToleratesTwo K) (x : PetersenEdge → ℕ) :
    deletionCoefficient K x 0 = 1 ∧ deletionCoefficient K x 1 = ∑ e, x e := by
  rw [low_coefficient survives x (by decide : 0 ≤ 2),low_coefficient survives x (by decide : 1 ≤ 2)]
  simp [Finset.powersetCard_one]

theorem two_coefficient {K : Kernel} (survives : ToleratesTwo K) (x : PetersenEdge → ℕ) :
    (deletionCoefficient K x 2 : ℤ) = Balance.pairCount Finset.univ (fun e => (x e : ℤ)) := by
  rw [low_coefficient survives x (le_refl 2)]
  simp only [Balance.pairCount,Nat.cast_sum,Nat.cast_prod]

/-- For two uniform failures, every eligible kernel attains exactly the same
best count. An unbalanced allocation loses at least one physical outage pair. -/
theorem two_deletion_dominance {K J : Kernel} (hK : ToleratesTwo K) (hJ : ToleratesTwo J)
    (x y : PetersenEdge → ℕ) (same : (∑ e, x e) = ∑ e, y e)
    (bal : ∀ e f, y e ≤ y f+1) :
    deletionCoefficient K x 2 ≤ deletionCoefficient J y 2 ∧
    (¬(∀ e f, x e ≤ x f+1) → deletionCoefficient K x 2 < deletionCoefficient J y 2) := by
  have even : Balance.EvenLengths Finset.univ (fun i => (y i : ℤ)) := by
    intro i _ j _
    change (y i : ℤ) ≤ (y j : ℤ) + 1
    exact_mod_cast bal i j
  have sums : (∑ i ∈ Finset.univ, (x i : ℤ)) = ∑ i ∈ Finset.univ, (y i : ℤ) := by exact_mod_cast same
  obtain ⟨_,weak,strict⟩ := Balance.compare_to_any_balanced Finset.univ _ _ even sums
  rw [← two_coefficient hK x,← two_coefficient hJ y] at weak strict
  constructor
  · exact_mod_cast weak
  · intro uneven
    have h : ¬Balance.EvenLengths Finset.univ (fun i => (x i : ℤ)) := by
      intro hx
      apply uneven
      intro e f
      have bound : (x e : ℤ) ≤ (x f : ℤ) + 1 := hx e (Finset.mem_univ _) f (Finset.mem_univ _)
      exact_mod_cast bound
    have := (strict h).2
    omega

end OMA.S_arxiv_2407_20217.GeneralChains

#print axioms OMA.S_arxiv_2407_20217.GeneralChains.two_deletion_dominance

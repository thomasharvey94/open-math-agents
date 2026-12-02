import Mathlib

/-! MathOverflow 60191, by Roland Bacher. Directional upper estimate in the plane,
including arbitrary common-boundary sets. A Cauchy-Crofton integration over
directions is the remaining step to the Euclidean perimeter ratio in the
accompanying handwritten proof. -/

namespace OMA.S_mo_60191
open Set MeasureTheory
open scoped Pointwise
noncomputable section

/-- Number of section endpoints in A, integrated over parallel lines. -/
def endpointProjection (K A : Set (ℝ × ℝ)) : ℝ := by
  classical
  let support := Prod.fst '' K
  let fiber := fun x : ℝ => {y : ℝ | (x,y)∈K}
  exact ∫x : ℝ, (if x∈support ∧ (x,sSup (fiber x))∈A then (1:ℝ) else 0)+
    (if x∈support ∧ (x,sInf (fiber x))∈A then 1 else 0)

/-- The sharp directional estimate underlying the planar reflection ratio. -/
theorem main : ∀ K : Set (ℝ × ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty → (∫z in K,z)=0 →
    endpointProjection K (-K)ᶜ ≤ 3*endpointProjection K (interior (-K)) ∧
    (sSup (Prod.fst '' K) ≠ -sInf (Prod.fst '' K) →
      endpointProjection K (-K)ᶜ < 3*endpointProjection K (interior (-K))) := by
  sorry

end
end OMA.S_mo_60191

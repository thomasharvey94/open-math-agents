import Mathlib

/-!
# Spike leakage and stable synthesis for wavelet coefficient edits

Source: https://mathoverflow.net/questions/46219
Credit: @thomasharvey94

An atom has an explicit coefficient response. The localization bounds give
a tolerance-dependent range for editing coefficients. Adjoint synthesis of
a normalized wavelet analysis gives the nearest consistent coefficient
array and an exact error decomposition.
-/

open scoped BigOperators InnerProduct

namespace OMA.S_mo_46219

noncomputable def mexicanHat (u : ℝ) : ℝ :=
  (1-u^2) * Real.exp (-(u^2)/2)

noncomputable def shannon (u : ℝ) : ℝ :=
  if u = 0 then 1 else
    (Real.sin (2*Real.pi*u)-Real.sin (Real.pi*u))/(Real.pi*u)

noncomputable def atom (ψ : ℝ → ℝ) (A s t b : ℝ) : ℝ :=
  A / Real.sqrt s * ψ ((t-b)/s)

noncomputable def windows {J : Type*} [Fintype J] (raw : J → ℝ) (j : J) : ℝ :=
  raw j / Real.sqrt (∑ l, (raw l)^2)

def addSpike {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (k : ι) (a : ℝ) : ι → ℝ :=
  fun j => x j + if j = k then a else 0

theorem main :
    (∀ (A s t b R : ℝ), 0 < s → 0 ≤ R → s*R ≤ |t-b| →
      |atom mexicanHat A s t b| ≤
        (|A| / Real.sqrt s) * 4 * Real.exp (-(R^2)/4)) ∧
    (∀ (A s t b R : ℝ), 0 < s → 0 < R → s*R ≤ |t-b| →
      |atom shannon A s t b| ≤ (|A| / Real.sqrt s) * (2/(Real.pi*R))) ∧
    (∀ {J : Type*} [Fintype J] (raw : J → ℝ), 0 < ∑ j, (raw j)^2 →
      ∑ j, (windows raw j)^2 = 1) ∧
    (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (W : E →ₗᵢ[ℂ] F),
      let S := W.toContinuousLinearMap.adjoint
      (∀ x : E, S (W x) = x) ∧
      (∀ (c : F) (x : E),
        ‖c-W x‖^2 = ‖c-W (S c)‖^2 + ‖S c-x‖^2) ∧
      (∀ (c : F) (x : E), ‖S c-x‖ ≤ ‖c-W x‖)) ∧
    (∀ {ι : Type} [DecidableEq ι] [Nonempty ι],
      ¬ ∃ repair : (ι → ℝ) → (ι → ℝ),
        (∀ x, repair x = x) ∧ ∀ x k a, repair (addSpike x k a) = x) := by
  sorry

end OMA.S_mo_46219

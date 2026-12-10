import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Optimal linear measurement operator

Source: https://mathoverflow.net/questions/299017, «Optimal linear measurement operator».
Credit: @thomasharvey94.

The signal belongs to the closed Euclidean unit ball. Each row of A has Euclidean
norm at most one, the noise is standard Gaussian, and the decision rule may be
any measurable function. This theorem gives the exact unrestricted minimax
answer when there are fewer measurements than signal coordinates. The shared
nullspace argument also applies to arbitrary additive probability noise. For
linear estimators it additionally gives the optimal white-noise risk lower
bound in every dimension, the matching shrinkage rule for every unit-row
tight sensing frame, and explicit admissible repeated-coordinate designs.
-/
namespace OMA.S_mo_299017

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sensor (m n : ℕ) := E n →ₗ[ℝ] E m

def allowed {m n : ℕ} (A : Sensor m n) : Prop :=
  ∀ (i : Fin m) (x : E n), |A x i| ≤ ‖x‖

noncomputable def risk {m n : ℕ} (ν : Measure (E m)) (A : Sensor m n)
    (f : E m → E n) (x : E n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖f (A x + z) - x‖ ^ 2) ∂ν

noncomputable def worst {m n : ℕ} (ν : Measure (E m)) (A : Sensor m n)
    (f : E m → E n) : ℝ≥0∞ :=
  ⨆ x : {x : E n // ‖x‖ ≤ 1}, risk ν A f x.val

noncomputable def minimax (m n : ℕ) : ℝ≥0∞ :=
  ⨅ A : {A : Sensor m n // allowed A},
    ⨅ f : {f : E m → E n // Measurable f}, worst (stdGaussian (E m)) A.val f.val

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def rowBudget {m n : ℕ} (A : Mat m n) : Prop := ∀ i, ∑ j, (A i j)^2 ≤ 1

def tight {m n : ℕ} (A : Mat m n) : Prop :=
  Aᵀ * A = ((m:ℝ)/(n:ℝ)) • (1 : Mat n n)

noncomputable def gaussianRisk {m n : ℕ} (A : Mat m n) (B : Mat n m)
    (x : Fin n → ℝ) : ℝ :=
  ∫ e, ∑ j, (B.mulVec (A.mulVec x + e) j - x j)^2
    ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1)

def repeats (r n : ℕ) : Mat (r*n) n :=
  fun i j => if (finProdFinEquiv.symm i : Fin r × Fin n).2 = j then 1 else 0

theorem main :
    (∀ (m n : ℕ), m < n → minimax m n = 1 ∧
      ∀ (ν : Measure (E m)) [IsProbabilityMeasure ν] (A : Sensor m n),
        worst ν A (fun _ => 0) = 1 ∧
        ∀ f : E m → E n, Measurable f → 1 ≤ worst ν A f) ∧
    (∀ (m n : ℕ), 0 < n → ∀ (A : Mat m n), rowBudget A →
      (∀ (B : Mat n m) (R : ℝ),
        (∀ x : Fin n → ℝ, (∑ j, (x j)^2) ≤ 1 → gaussianRisk A B x ≤ R) →
          (n:ℝ)^2 / ((m:ℝ)+(n:ℝ)^2) ≤ R) ∧
      (tight A → ∀ x : Fin n → ℝ, (∑ j, (x j)^2) ≤ 1 →
        gaussianRisk A (((n:ℝ)/((m:ℝ)+(n:ℝ)^2)) • Aᵀ) x ≤
          (n:ℝ)^2 / ((m:ℝ)+(n:ℝ)^2))) ∧
    (∀ r n : ℕ, 0 < n → rowBudget (repeats r n) ∧ tight (repeats r n)) := by
  sorry

end OMA.S_mo_299017

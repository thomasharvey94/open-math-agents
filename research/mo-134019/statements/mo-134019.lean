import Mathlib

/-!
Tilted product integration for a possibly singular quadratic.
Source: https://mathoverflow.net/questions/134019
Credit: @thomasharvey94
-/

open MeasureTheory Matrix Finset Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise Function

namespace OMA.S_mo_134019

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def BilinearSymmetric {n : ℕ} (A : Mat n) : Prop :=
  ∀ x y : Vec n, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x)

def QuadraticNonnegative {n : ℕ} (A : Mat n) : Prop :=
  ∀ x : Vec n, 0 ≤ x ⬝ᵥ (A *ᵥ x)

noncomputable def l1 {n : ℕ} (x : Vec n) : ℝ := ∑ i, |x i|

noncomputable def original {n : ℕ} (A : Mat n) (b x : Vec n) : ℝ :=
  Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + b ⬝ᵥ x - l1 x)

noncomputable def oneTilt (s x : ℝ) : ℝ := Real.exp (s * x - |x|)
noncomputable def oneNorm (s : ℝ) : ℝ := 2 / (1 - s ^ 2)
noncomputable def oneDensity (s x : ℝ) : ℝ := oneTilt s x / oneNorm s
noncomputable def oneProposal (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (oneDensity s x))
noncomputable def normalizer {n : ℕ} (s : Vec n) : ℝ := ∏ i, oneNorm (s i)

noncomputable def density {n : ℕ} (s x : Vec n) : ℝ :=
  (∏ i, oneTilt (s i) (x i)) / normalizer s

noncomputable def proposal {n : ℕ} (s : Vec n) : Measure (Vec n) :=
  volume.withDensity (fun x => ENNReal.ofReal (density s x))

noncomputable def weight {n : ℕ} (A : Mat n) (c x : Vec n) : ℝ :=
  Real.exp (-((x - c) ⬝ᵥ (A *ᵥ (x - c))) / 2)

noncomputable def scale {n : ℕ} (A : Mat n) (c s : Vec n) : ℝ :=
  Real.exp ((c ⬝ᵥ (A *ᵥ c)) / 2) * normalizer s

/-- The integral of the quadratic with an absolute-value penalty is finite
precisely under the strict nullspace test. In the finite case, an independent
tilted product proposal gives its value and a sampling-error certificate. -/
theorem main : ∀ (n : ℕ) (A : Mat n) (b : Vec n), BilinearSymmetric A →
    QuadraticNonnegative A →
    ((∫⁻ x, ENNReal.ofReal (original A b x)) < ∞ ↔
      (∃ c : Vec n, ∀ i, |(b - A *ᵥ c) i| < 1)) ∧
    ((∃ c : Vec n, ∀ i, |(b - A *ᵥ c) i| < 1) ↔
      ∀ v : Vec n, v ≠ 0 → A *ᵥ v = 0 → |b ⬝ᵥ v| < l1 v) ∧
    (∀ c : Vec n, let s := b - A *ᵥ c; (∀ i, |s i| < 1) →
      IsProbabilityMeasure (proposal s) ∧ proposal s = Measure.pi (fun i => oneProposal (s i)) ∧
      Integrable (original A b) ∧
      (∫ x, original A b x) = scale A c s * (∫ x, weight A c x ∂proposal s) ∧
      (∀ x, 0 < weight A c x ∧ weight A c x ≤ 1) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : ℕ), 0 < N → ∀ (X : Fin N → Ω → Vec n), iIndepFun X P →
        (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) (proposal s) P) →
        ∀ δ : ℝ, 0 ≤ δ →
          P.real {ω | scale A c s * δ ≤
            |scale A c s * ((∑ i, weight A c (X i ω)) / (N : ℝ)) - (∫ x, original A b x)|} ≤
              2 * Real.exp (-2 * (N : ℝ) * δ ^ 2))) ∧
    (∀ K estimate p ε : ℝ, 0 < K → ε < estimate → |estimate - p| ≤ ε →
      0 < K * p ∧ |K * estimate - K * p| / (K * p) ≤ ε / (estimate - ε)) := by sorry

end OMA.S_mo_134019

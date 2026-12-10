import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Detection regions under a strict false-alarm budget

Source: https://mathoverflow.net/q/119318. Contributor: @thomasharvey94.
P is the target signal law and Q the equally weighted competing mixture. The
results apply more generally to any such laws. The likelihood certificate is
the Neyman–Pearson lemma, with randomization allowed on ties. -/
namespace OMA.S_mo_119318

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

abbrev Vec (n : ℕ) := Fin n → ℝ

def mass {n : ℕ} (p d : Vec n) : ℝ := ∑ i, d i * p i

def upper {n : ℕ} (p q : Vec n) (b k : ℝ) : ℝ :=
  k * b + ∑ i, max (p i - k * q i) 0

def falseCount (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.fst).sum
def trueCount (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).sum

def best : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (c,a)::rest, b =>
      if c ≤ b then max (best rest b) (a + best rest (b-c)) else best rest b

def strictOptimality : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [Q.OuterRegular] [NullSingletonClass Q] (ε : ℝ) (D : Set X),
    MeasurableSet D → Q.real D < ε →
    ((∀ A : Set X, MeasurableSet A → Q.real A < ε → P.real A ≤ P.real D) ↔
      P.real D = 1)

def strictApproximation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [P.OuterRegular] [NullSingletonClass P] (ε δ : ℝ) (D : Set X),
    0 < ε → 0 < δ → MeasurableSet D → Q.real D ≤ ε →
    ∃ A ⊆ D, MeasurableSet A ∧ Q.real A < ε ∧ P.real D - δ < P.real A

def gaussianNonattainment : Prop :=
  ∀ (signal competitor : ℝ) (variance : ℝ≥0), variance ≠ 0 → ∀ ε : ℝ, ε ≤ 1 →
    ¬ ∃ D : Set ℝ, MeasurableSet D ∧ (gaussianReal competitor variance).real D < ε ∧
      ∀ A : Set ℝ, MeasurableSet A → (gaussianReal competitor variance).real A < ε →
        (gaussianReal signal variance).real A ≤ (gaussianReal signal variance).real D

def likelihoodOptimality : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (p q u v : X → ℝ) (k : ℝ),
    0 ≤ k → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
    (∀ x, k * q x < p x → u x = 1) → (∀ x, p x < k * q x → u x = 0) →
    Integrable (fun x => u x * p x) μ → Integrable (fun x => v x * p x) μ →
    Integrable (fun x => u x * q x) μ → Integrable (fun x => v x * q x) μ →
    (∫ x, v x * q x ∂μ) ≤ (∫ x, u x * q x ∂μ) →
    (∫ x, v x * p x ∂μ) ≤ (∫ x, u x * p x ∂μ)

def quantizedCertificate : Prop :=
  ∀ (n : ℕ) (p q : Vec n) (b k : ℝ), 0 ≤ k →
    (∀ d : Vec n, (∀ i, 0 ≤ d i ∧ d i ≤ 1) → mass q d ≤ b →
      mass p d ≤ upper p q b k) ∧
    (∀ (d : Vec n) (j : Fin n) (θ : ℝ), 0 ≤ p j → 0 ≤ θ → θ ≤ 1 →
      p j = k * q j → d j = 0 →
      (∀ i, k*q i < p i → d i = 1) → (∀ i, p i < k*q i → d i = 0) →
      mass q d + θ*q j = b →
      mass p d + θ*p j = upper p q b k ∧
      ∀ v : Vec n, (∀ i, 0 ≤ v i ∧ v i ≤ 1) → mass q v ≤ b →
        mass p v - mass p d ≤ θ * p j ∧ mass p v - mass p d ≤ p j)

def deterministicOptimum : Prop := ∀ (bins : List (ℕ × ℕ)) (cap : ℕ),
  (∃ use : List (ℕ × ℕ), use.Sublist bins ∧ falseCount use ≤ cap ∧
      trueCount use = best bins cap) ∧
    ∀ use : List (ℕ × ℕ), use.Sublist bins → falseCount use ≤ cap →
      trueCount use ≤ best bins cap

theorem main : strictOptimality ∧ strictApproximation ∧ gaussianNonattainment ∧
    likelihoodOptimality ∧ quantizedCertificate ∧ deterministicOptimum := by
  sorry

end OMA.S_mo_119318

import Mathlib

/-!
# Simultaneous error of the Pearson sample correlation matrix
Source: https://mathoverflow.net/questions/215710
Contributor: @thomasharvey94

Independent rows are the sampling convention. We distinguish a jointly
Gaussian row from a row whose individual coordinates are standard normal.
The latter need not have a Gaussian copula. No nonsingularity assumption
on the population correlation matrix is needed. The maximum is encoded
as existence of a violating off-diagonal pair.
-/

namespace OMA.S_mo_215710

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Row (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Table (n T : ℕ) := Fin T → Row n

noncomputable def empiricalMean {n T : ℕ} (x : Table n T) (i : Fin n) : ℝ :=
  (∑ a, x a i) / T

noncomputable def crossSum {n T : ℕ} (x : Table n T) (i j : Fin n) : ℝ :=
  ∑ a, (x a i - empiricalMean x i) * (x a j - empiricalMean x j)

noncomputable def pearson {n T : ℕ} (x : Table n T) (i j : Fin n) : ℝ :=
  crossSum x i j / Real.sqrt (crossSum x i i * crossSum x j j)

def bad {n T : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Set (Table n T) :=
  {x | ∃ i j, i < j ∧ t ≤ |pearson x i j - R i j|}

def gaussianMarginals (n : ℕ) (P : Measure (Row n)) : Prop :=
  ∀ i : Fin n, P.map (fun x => x i) = gaussianReal 0 1

noncomputable def popCorr {n : ℕ} (P : Measure (Row n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, x i * x j ∂P

def jointNormalBound : Prop :=
  ∀ (n T : ℕ), 3 ≤ T → ∀ (R : Matrix (Fin n) (Fin n) ℝ), R.PosSemidef →
    (∀ i, R i i = 1) → ∀ t : ℝ, 0 < t → t < 2 →
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real (bad R t) ≤
      (n.choose 2 : ℝ) * ((1 - t^2 / 4) / (1 + t^2 / 4)) ^ (T - 2)

/-- With at most two latent dimensions all pairs share the same distortion.
The bound then has no factor depending on the number of channels. -/
def rankTwoBound : Prop :=
  ∀ (n T : ℕ), 3 ≤ T → ∀ (R : Matrix (Fin n) (Fin n) ℝ), R.PosSemidef →
    (∀ i, R i i = 1) → R.rank ≤ 2 → ∀ t : ℝ, 0 < t → t < 2 →
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real (bad R t) ≤
      ((1 - t^2 / 4) / (1 + t^2 / 4)) ^ (T - 2)

def marginalNormalBound : Prop :=
  ∀ (n T : ℕ), 3 ≤ T → ∀ (P : Measure (Row n)) [IsProbabilityMeasure P],
    gaussianMarginals n P → ∀ t : ℝ, 0 < t → t < 2 →
    let a := t / (2 * (2 + t))
    (Measure.pi (fun _ : Fin T => P)).real (bad (popCorr P) t) ≤
      2 * (n * (n + 1) / 2 : ℝ) * Real.exp (-(T : ℝ) * a^2 / (64 + 8*a)) +
      2 * n * Real.exp (-(T : ℝ) * a / 2)

theorem main : jointNormalBound ∧ rankTwoBound ∧ marginalNormalBound := by
  sorry

end OMA.S_mo_215710

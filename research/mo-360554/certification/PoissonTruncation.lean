import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open scoped BigOperators

namespace PoissonTruncation

/-- The Poisson mass at `m`, before multiplication by `exp (-μ)`. -/
noncomputable def weight (μ : ℝ) (m : ℕ) : ℝ := μ ^ m / (m.factorial : ℝ)

/-- The sum of the unnormalized masses through `M`, inclusive. -/
noncomputable def prefixMass (μ : ℝ) (M : ℕ) : ℝ := ∑ m ∈ Finset.range (M + 1), weight μ m

/-- The sum of the unnormalized hit masses through `M`, inclusive. -/
noncomputable def prefixHit (μ : ℝ) (p : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), weight μ m * p m

/-- A geometric upper bound for the unnormalized mass above `M`. -/
noncomputable def tailBound (μ : ℝ) (M : ℕ) : ℝ :=
  weight μ (M + 1) / (1 - μ / ((M : ℝ) + 2))

/-- The Poisson-weighted average of an arrival-conditioned hit probability. -/
noncomputable def weightedProbability (μ : ℝ) (p : ℕ → ℝ) : ℝ :=
  ∑' m, Real.exp (-μ) * (weight μ m * p m)

private theorem weight_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) : 0 ≤ weight μ m := by
  unfold weight
  positivity

private theorem weight_succ (μ : ℝ) (m : ℕ) :
    weight μ (m + 1) = weight μ m * (μ / ((m : ℝ) + 1)) := by
  simp only [weight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_mul_div_comm]
  rw [mul_comm ((m : ℝ) + 1)]

theorem summable_weight (μ : ℝ) : Summable (weight μ) := Real.summable_pow_div_factorial μ

theorem tsum_weight (μ : ℝ) : (∑' m, weight μ m) = Real.exp μ := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

theorem tsum_poisson_mass (μ : ℝ) : (∑' m, Real.exp (-μ) * weight μ m) = 1 := by
  rw [tsum_mul_left, tsum_weight, ← Real.exp_add]
  simp

theorem summable_weightedProbability {μ : ℝ} (hμ : 0 ≤ μ) {p : ℕ → ℝ}
    (hp₀ : ∀ m, 0 ≤ p m) (hp₁ : ∀ m, p m ≤ 1) :
    Summable (fun m ↦ Real.exp (-μ) * (weight μ m * p m)) := by
  apply Summable.mul_left
  exact (summable_weight μ).of_nonneg_of_le
    (fun m ↦ mul_nonneg (weight_nonneg hμ m) (hp₀ m))
    (fun m ↦ mul_le_of_le_one_right (weight_nonneg hμ m) (hp₁ m))

private theorem weight_le_geometric {μ : ℝ} (hμ : 0 ≤ μ) (M k : ℕ) :
    weight μ (k + (M + 1)) ≤ weight μ (M + 1) * (μ / ((M : ℝ) + 2)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ + (M + 1) = k + (M + 1) + 1 by omega, weight_succ, pow_succ]
    rw [← mul_assoc (weight μ (M + 1))]
    have hden : (M : ℝ) + 2 ≤ ((k + (M + 1) : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hratio : μ / (((k + (M + 1) : ℕ) : ℝ) + 1) ≤ μ / ((M : ℝ) + 2) :=
      div_le_div_of_nonneg_left hμ (by positivity) hden
    have hratio₀ : 0 ≤ μ / ((M : ℝ) + 2) := by positivity
    exact mul_le_mul ih hratio (by positivity)
      (mul_nonneg (weight_nonneg hμ _) (pow_nonneg hratio₀ _))

/-- The omitted weight after cutoff `M` is bounded by its first term divided by
one minus the upper bound on successive ratios. -/
theorem tail_le_bound {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) (hM : μ < (M : ℝ) + 2) :
    (∑' k : ℕ, weight μ (k + (M + 1))) ≤ tailBound μ M := by
  have hratio₀ : 0 ≤ μ / ((M : ℝ) + 2) := by positivity
  have hratio₁ : μ / ((M : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 hM
  have htail : Summable (fun k : ℕ ↦ weight μ (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).2 (summable_weight μ)
  calc
    _ ≤ ∑' k : ℕ, weight μ (M + 1) * (μ / ((M : ℝ) + 2)) ^ k :=
      htail.tsum_le_tsum (weight_le_geometric hμ M)
        ((summable_geometric_of_lt_one hratio₀ hratio₁).mul_left _)
    _ = tailBound μ M := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hratio₀ hratio₁, tailBound]
      exact (div_eq_mul_inv _ _).symm

private theorem normalized_bounds {S H B R Q : ℝ}
    (hS : 0 < S) (hH₀ : 0 ≤ H) (hHS : H ≤ S)
    (hQ₀ : 0 ≤ Q) (hQR : Q ≤ R) (hRB : R ≤ B) :
    H / (S + B) ≤ (H + Q) / (S + R) ∧ (H + Q) / (S + R) ≤ (H + B) / (S + B) := by
  have hSR : 0 < S + R := by linarith
  have hSB : 0 < S + B := by linarith
  constructor
  · calc
      H / (S + B) ≤ H / (S + R) := div_le_div_of_nonneg_left hH₀ hSR (by linarith)
      _ ≤ (H + Q) / (S + R) := div_le_div_of_nonneg_right (by linarith) hSR.le
  · calc
      (H + Q) / (S + R) ≤ (H + R) / (S + R) :=
        div_le_div_of_nonneg_right (by linarith) hSR.le
      _ ≤ (H + B) / (S + B) := by
        apply (div_le_div_iff₀ hSR hSB).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hHS) (sub_nonneg.mpr hRB)]

/-- Certified lower and upper bounds for the full Poisson-weighted probability.
The only assumptions on the conditional probabilities are that they lie in `[0, 1]`. -/
theorem probability_interval {μ : ℝ} (hμ : 0 ≤ μ) (p : ℕ → ℝ)
    (hp₀ : ∀ m, 0 ≤ p m) (hp₁ : ∀ m, p m ≤ 1) (M : ℕ) (hM : μ < (M : ℝ) + 2) :
    prefixHit μ p M / (prefixMass μ M + tailBound μ M) ≤ weightedProbability μ p ∧
      weightedProbability μ p ≤
        (prefixHit μ p M + tailBound μ M) / (prefixMass μ M + tailBound μ M) := by
  let S := prefixMass μ M
  let H := prefixHit μ p M
  let R := ∑' k : ℕ, weight μ (k + (M + 1))
  let Q := ∑' k : ℕ, weight μ (k + (M + 1)) * p (k + (M + 1))
  have hm₀ : ∀ m, 0 ≤ weight μ m * p m :=
    fun m ↦ mul_nonneg (weight_nonneg hμ m) (hp₀ m)
  have hm₁ : ∀ m, weight μ m * p m ≤ weight μ m :=
    fun m ↦ mul_le_of_le_one_right (weight_nonneg hμ m) (hp₁ m)
  have hw := summable_weight μ
  have hh := hw.of_nonneg_of_le hm₀ hm₁
  have hR : Summable (fun k : ℕ ↦ weight μ (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).2 hw
  have hQ : Summable (fun k : ℕ ↦ weight μ (k + (M + 1)) * p (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).2 hh
  have hS : 0 < S := by
    have hone : weight μ 0 ≤ S := by
      apply Finset.single_le_sum (fun m _ ↦ weight_nonneg hμ m)
      exact Finset.mem_range.mpr (Nat.succ_pos M)
    simp [weight] at hone
    linarith
  have hH₀ : 0 ≤ H := Finset.sum_nonneg (fun m _ ↦ hm₀ m)
  have hHS : H ≤ S := Finset.sum_le_sum (fun m _ ↦ hm₁ m)
  have hQ₀ : 0 ≤ Q := tsum_nonneg (fun k ↦ hm₀ (k + (M + 1)))
  have hQR : Q ≤ R := hQ.tsum_le_tsum (fun k ↦ hm₁ (k + (M + 1))) hR
  have hRB : R ≤ tailBound μ M := tail_le_bound hμ M hM
  have hden : S + R = Real.exp μ := (hw.sum_add_tsum_nat_add (M + 1)).trans (tsum_weight μ)
  have hnum : H + Q = ∑' m, weight μ m * p m := hh.sum_add_tsum_nat_add (M + 1)
  have hnormalize : weightedProbability μ p = (H + Q) / (S + R) := by
    rw [weightedProbability, tsum_mul_left, hden, hnum, Real.exp_neg, div_eq_inv_mul]
  rw [hnormalize]
  exact normalized_bounds hS hH₀ hHS hQ₀ hQR hRB

/-- The certified interval has width `B / (S + B)`. -/
theorem interval_width (μ : ℝ) (p : ℕ → ℝ) (M : ℕ) :
    (prefixHit μ p M + tailBound μ M) / (prefixMass μ M + tailBound μ M) -
      prefixHit μ p M / (prefixMass μ M + tailBound μ M) =
        tailBound μ M / (prefixMass μ M + tailBound μ M) := by
  rw [← sub_div, add_sub_cancel_left]

end PoissonTruncation

#print axioms PoissonTruncation.probability_interval

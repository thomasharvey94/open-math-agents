import Mathlib

open MeasureTheory ProbabilityTheory

namespace PearsonSample

theorem normal_square_exponential :
    (∫ x : ℝ, Real.exp (3*x^2/8) ∂gaussianReal 0 1) = 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have he (x : ℝ) : (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) *
      Real.exp (3*x^2/8) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/8:ℝ)*x^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2 <;> ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have heq : Real.sqrt (Real.pi / (1/8)) = 2 * Real.sqrt (2*Real.pi) := by
    apply le_antisymm <;> apply le_of_sq_le_sq <;>
      first | positivity | (rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; linarith)
  rw [heq]
  field_simp

theorem integrable_normal_square_exponential :
    Integrable (fun x : ℝ => Real.exp (3*x^2/8)) (gaussianReal 0 1) :=
  by_contra fun h => by have hh := integral_undef h; rw [normal_square_exponential] at hh; norm_num at hh

private theorem exp_remainder (u : ℝ) : Real.exp u ≤ 1+u + u^2*Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
  have hr : |Real.exp u -(1+u)| ≤ u^2*Real.exp |u| := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  linarith [le_abs_self (Real.exp u-(1+u))]

private theorem exp_large : (9/2:ℝ) ≤ Real.exp (5/3-1/64) := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 5/3-1/64 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

/-- A pointwise envelope for a centered product with unit-variance marginals.
Its expectation under arbitrary Gaussian marginals is at most 16. -/
theorem centered_product_envelope {x y ρ s : ℝ} (hρ : |ρ| ≤ 1) (hs : |s| ≤ 1/64) :
    Real.exp (s*(x*y-ρ)) ≤ 1+s*(x*y-ρ) +
      4*s^2*(Real.exp (3*x^2/8)+Real.exp (3*y^2/8)) := by
  let z := (x^2+y^2)/2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have huv : |x*y-ρ| ≤ 1+z := by
    calc
      _ ≤ |x*y|+|ρ| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; dsimp [z]; nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hsuv : |s*(x*y-ρ)| ≤ (1+z)/64 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hs huv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/64)]
  have hlinear : 1+z ≤ 6*Real.exp ((z-5)/6) := by
    linarith [Real.add_one_le_exp ((z-5)/6)]
  have hdiv : 36 ≤ 8*Real.exp (5/3-1/64) := by linarith [exp_large]
  have hfac : 36*Real.exp (-(5/3-1/64)) ≤ 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hdiv
  have hterm : (x*y-ρ)^2*Real.exp |s*(x*y-ρ)| ≤ 8*Real.exp (3*z/8) := by
    calc
      _ ≤ (6*Real.exp ((z-5)/6))^2 * Real.exp ((1+z)/64) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr hsuv) (Real.exp_nonneg _) (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (huv.trans hlinear) 2
      _ = (36*Real.exp (-(5/3-1/64))) * Real.exp ((1/3+1/64)*z) := by
        have hl : (6*Real.exp ((z-5)/6))^2 * Real.exp ((1+z)/64) =
            36*Real.exp (2*((z-5)/6)+(1+z)/64) := by
          rw [Real.exp_add, show 2*((z-5)/6)=(z-5)/6+(z-5)/6 by ring,Real.exp_add]
          ring
        rw [hl,mul_assoc,← Real.exp_add]
        congr 2 <;> ring
      _ ≤ 8*Real.exp (3*z/8) := by
        apply mul_le_mul hfac (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by norm_num)
        nlinarith
  have avg : Real.exp (3*z/8) ≤ (Real.exp (3*x^2/8)+Real.exp (3*y^2/8))/2 := by
    have hh := convexOn_exp.2 (Set.mem_univ (3*x^2/8)) (Set.mem_univ (3*y^2/8))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at hh
    calc
      _ = Real.exp ((1/2)*(3*x^2/8)+(1/2)*(3*y^2/8)) := by congr 1; dsimp [z]; ring
      _ ≤ _ := hh
      _ = _ := by ring
  have h := exp_remainder (s*(x*y-ρ))
  rw [mul_pow, mul_assoc] at h
  nlinarith [mul_le_mul_of_nonneg_left hterm (sq_nonneg s),
    mul_le_mul_of_nonneg_left avg (show 0 ≤ 8*s^2 by positivity)]

end PearsonSample

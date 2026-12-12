import Mathlib

namespace Assignment
open Finset

/-- One row of the change of basis has a nonzero diagonal even near the first pole. -/
theorem row_diag (q : ℂ) (hq : ‖q‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ ‖1 - q + q * x‖ ∧ ‖1 - q‖ ≤ (1 + x) * ‖1 - q + q * x‖ := by
  have half : (1 - x/2) * ‖1 - q‖ ≤ ‖1 - q + q * x‖ := by
    have A : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    have B : ‖1 - q‖ ^ 2 ≤ 4 := by
      have h := norm_sub_le (1 : ℂ) q
      rw [norm_one] at h
      nlinarith [norm_nonneg (1 - q)]
    have id : ‖1 - q + q * x‖ ^ 2 =
        (1-x) * ‖1-q‖^2 + x^2 + x*(1-x)*(1-‖q‖^2) := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
        Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have D : ((1-x/2)*‖1-q‖)^2 ≤ ‖1-q+q*x‖^2 := by
      rw [id]
      nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr B),
        mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (sub_nonneg.mpr A)]
    nlinarith only [D,norm_nonneg (1-q+q*x)]
  constructor
  · rw [show (1-q+q*x : ℂ) = 1-q*(↑(1-x : ℝ)) by push_cast; ring]
    have h := norm_sub_norm_le (1 : ℂ) (q * ↑(1-x : ℝ))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx')] at h
    nlinarith
  · exact le_trans (b := (1+x)*((1-x/2)*‖1-q‖))
      (by nlinarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (norm_nonneg (1-q))])
      (mul_le_mul_of_nonneg_left half (by positivity))

theorem decay {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * (1+b) ≤ 1) (r : ℕ) :
    (1 + r*b) * a^r ≤ 1 := by
  have first : 1 + r*b ≤ (1+b)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+b),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg b)]
  apply le_trans (mul_le_mul_of_nonneg_right first (pow_nonneg ha r))
  rw [← mul_pow, mul_comm (1+b)]
  exact pow_le_one₀ (by positivity) h

end Assignment

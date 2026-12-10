import Mathlib

namespace NoisyLocation

/-- For a Student cutoff above 1, this is the Cauchy angular rejection
probability at a positive ratio of the two conditional Gaussian scales. -/
noncomputable def rejection (k r : ℝ) : ℝ :=
  Real.arctan (((1 / k - k) * r) / (1 + r ^ 2)) / Real.pi

theorem max_at_equal {k r : ℝ} (hk : 0 < k) (hk' : k < 1) (hr : 0 < r) :
    rejection k r ≤ rejection k 1 ∧ (rejection k r = rejection k 1 ↔ r = 1) := by
  have hdiff : 0 < 1 / k - k := by
    have : k * k < 1 := by nlinarith [mul_pos hk (sub_pos.mpr hk')]
    exact sub_pos.mpr ((lt_div_iff₀ hk).2 this)
  have hden : 0 < 1 + r ^ 2 := by positivity
  have heq : (1 / k - k) * r / (1 + r ^ 2) ≤ (1 / k - k) / 2 := by
    apply (div_le_div_iff₀ hden (by norm_num)).2
    nlinarith [mul_nonneg hdiff.le (sq_nonneg (r-1))]
  have hlt (hne : r ≠ 1) : (1 / k - k) * r / (1 + r ^ 2) < (1 / k - k) / 2 := by
    apply (div_lt_div_iff₀ hden (by norm_num)).2
    nlinarith [mul_pos hdiff (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  unfold rejection
  norm_num only [one_pow, mul_one, one_add_one_eq_two]
  constructor
  · exact div_le_div_of_nonneg_right (Real.arctan_strictMono.monotone heq) Real.pi_pos.le
  · constructor
    · intro hh
      by_contra hn
      exact (ne_of_lt (div_lt_div_of_pos_right (Real.arctan_strictMono (hlt hn)) Real.pi_pos)) hh
    · rintro rfl
      norm_num

end NoisyLocation

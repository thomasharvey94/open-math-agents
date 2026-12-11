import Mathlib

namespace SensorCover

/-- The midpoint loss minus the bridge loss, with a and b correlations to the two sensors. -/
theorem midpoint_gap (a b : ℝ) (h : 0 ≤ a*b) (h1 : a*b < 1) :
    (1-a*b)/(1+a*b) - (1-a^2)*(1-b^2)/(1-(a*b)^2) =
        (a-b)^2/(1-(a*b)^2) := by
  have hd : 0 < 1-(a*b)^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+a*b)]
  have hplus : 0 < 1+a*b := by linarith
  rw [sub_eq_iff_eq_add, ← add_div, div_eq_div_iff hplus.ne' hd.ne']
  ring

/-- At robustness r, both end groups contain r sensors and every r-step span is bounded.
    Dividing the sensor count into r*(k+1)+t with t<r gives a necessary length limit. -/
theorem coverage_limit (x : ℕ → ℝ) (r k t : ℕ) (ht : t < r)
    (b g length : ℝ) (first : ∀ i < r, x i ≤ b)
    (last : length-b ≤ x (t+k*r))
    (gaps : ∀ i, i+r < (k+1)*r+t → x (i+r) ≤ x i+g) :
    length ≤ 2*b + (k:ℝ)*g := by
  have h : ∀ j ≤ k, x (t+j*r) ≤ b+(j:ℝ)*g := by
    intro j
    induction j with
    | zero => intro _; simpa using first t ht
    | succ j ih =>
      intro hj
      have hnat : (j+1)*r ≤ k*r := Nat.mul_le_mul_right r hj
      have hi : (t+j*r)+r < (k+1)*r+t := by
        rw [Nat.add_mul, Nat.one_mul] at hnat ⊢
        omega
      have hh := gaps (t+j*r) hi
      rw [Nat.succ_mul, ← Nat.add_assoc]
      push_cast
      linarith [ih (by omega : j ≤ k)]
  linarith [h k (le_refl _)]

end SensorCover

#print axioms SensorCover.midpoint_gap
#print axioms SensorCover.coverage_limit

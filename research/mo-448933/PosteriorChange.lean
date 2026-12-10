import Mathlib

namespace PosteriorChange

private theorem upper (a b p x y : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ b^2*p)
    (hy : a^2*(1-p) ≤ y) (hs : 0 < x+y) :
    x/(x+y)-p ≤ (b-a)/(b+a) := by
  have hb : 0 < b := ha.trans_le hab
  have hsum : 0 < b+a := by positivity
  have hpos : 0 < b^2*p+a^2*(1-p) := by
    nlinarith [sq_pos_of_pos ha, mul_nonneg hp (show 0 ≤ b^2-a^2 by nlinarith [sq_nonneg (b-a)])]
  have hrat : x/(x+y) ≤ b^2*p/(b^2*p+a^2*(1-p)) := by
    apply (div_le_div_iff₀ hs hpos).mpr
    have h := mul_le_mul hx' hy (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp'))
      (mul_nonneg (sq_nonneg _) hp)
    nlinarith only [h]
  apply le_trans (sub_le_sub_right hrat p)
  rw [sub_le_iff_le_add]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (a-(a+b)*p))]

/-- If relative likelihoods range between a² and b², the posterior event
probability changes by at most (b-a)/(b+a). Common likelihood factors cancel. -/
theorem event_bound (a b p x y : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : a^2*p ≤ x) (hx' : x ≤ b^2*p)
    (hy : a^2*(1-p) ≤ y) (hy' : y ≤ b^2*(1-p)) :
    |x/(x+y)-p| ≤ (b-a)/(b+a) := by
  have hs : 0 < x+y := by nlinarith only [hx, hy, sq_pos_of_pos ha]
  have hx0 := (mul_nonneg (sq_nonneg a) hp).trans hx
  have hy0 := (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hp')).trans hy
  apply abs_le.mpr
  constructor
  · have h := upper a b (1-p) y x ha hab (by linarith) (by linarith) hy0 hy'
      (by simpa using hx) (by linarith)
    rw [add_comm y x] at h
    have heq : y/(x+y) = 1-x/(x+y) := by field_simp; ring
    rw [heq] at h
    linarith
  · exact upper a b p x y ha hab hp hp' hx0 hx' hy hs

end PosteriorChange

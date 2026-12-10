import Mathlib

/-!
# Bounds for a vibration envelope-spectrum marker

Use r for the baseline norm, s for the perturbed norm, q for the
perturbation norm and t for its projection on the baseline unit vector.
In an inner-product space, expansion of the square and Cauchy-Schwarz
give the algebraic hypotheses below.
-/

namespace VibrationMarker

theorem tangent_remainder
    {r s q t b : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (ht₀ : -q ≤ t) (ht₁ : t ≤ q) (hb : q ≤ b)
    (hgeom : s^2 = r^2 + 2*r*t + q^2) :
    0 ≤ s-r-t ∧ s-r-t = (q^2-(s-r)^2)/(2*r) ∧
      s-r-t ≤ min (2*b) (b^2/(2*r)) := by
  have hprod : 0 ≤ (q-t)*(q+t) := mul_nonneg (sub_nonneg.mpr ht₁) (by linarith)
  have hpos : 0 ≤ s-r-t := by
    by_cases h : 0 ≤ r+t
    · have hsq : (r+t)^2 ≤ s^2 := by nlinarith only [hgeom,hprod]
      have hh : r+t ≤ s := (sq_le_sq₀ h hs).mp hsq
      linarith
    · linarith [le_of_lt (lt_of_not_ge h)]
  have heq : s-r-t = (q^2-(s-r)^2)/(2*r) := by
    apply (eq_div_iff (by positivity : 2*r ≠ 0)).2
    nlinarith only [hgeom]
  have hupper : s ≤ r+q := by
    have hsq : s^2 ≤ (r+q)^2 := by
      have hm := mul_le_mul_of_nonneg_left ht₁ hr.le
      nlinarith only [hgeom,hm]
    exact (sq_le_sq₀ hs (by positivity)).mp hsq
  refine ⟨hpos,heq,le_min ?_ ?_⟩
  · linarith
  · rw [heq]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2*r)).2
    have hqb := pow_le_pow_left₀ hq hb 2
    nlinarith only [hqb, sq_nonneg (s-r)]

theorem far_norm_remainder
    {r s q t b : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (ht₀ : -q ≤ t) (ht₁ : t ≤ q) (hb : q ≤ b) (hbr : 2*r ≤ b)
    (hgeom : s^2 = r^2 + 2*r*t + q^2) :
    s-r-t ≤ 2*(b-r) := by
  obtain ⟨_,heq,_⟩ := tangent_remainder hr hs hq ht₀ ht₁ hb hgeom
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).2
  by_cases h : q ≤ 2*r
  · have hsq := pow_le_pow_left₀ hq h 2
    have hm := mul_le_mul_of_nonneg_left hbr hr.le
    nlinarith only [hsq,hm,sq_nonneg (s-r)]
  · have hsq : (q-r)^2 ≤ s^2 := by
      have hm := mul_le_mul_of_nonneg_left ht₀ hr.le
      nlinarith only [hm,hgeom]
    have hlow : q-r ≤ s := (sq_le_sq₀ (by linarith : 0 ≤ q-r) hs).mp hsq
    have hsq' := pow_le_pow_left₀ (by linarith : 0 ≤ q-2*r)
      (by linarith : q-2*r ≤ s-r) 2
    have hm := mul_le_mul_of_nonneg_left hb hr.le
    nlinarith only [hsq',hm]

theorem relative_error_endpoint
    {m l u t : ℝ} (hm : 0 ≤ m) (hl : 0 < l)
    (h₁ : l ≤ t) (h₂ : t ≤ u) :
    |m-t|/t ≤ max (|m-l|/l) (|m-u|/u) := by
  have ht := hl.trans_le h₁
  have hu := ht.trans_le h₂
  by_cases h : t ≤ m
  · apply le_trans _ (le_max_left _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h₁.trans h))]
    apply (div_le_div_iff₀ ht hl).2
    have hh := mul_le_mul_of_nonneg_left h₁ hm
    nlinarith only [hh]
  · have h' := le_of_lt (lt_of_not_ge h)
    apply le_trans _ (le_max_right _ _)
    rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (h'.trans h₂))]
    apply (div_le_div_iff₀ ht hu).2
    have hh := mul_le_mul_of_nonneg_left h₂ hm
    nlinarith only [hh]

end VibrationMarker

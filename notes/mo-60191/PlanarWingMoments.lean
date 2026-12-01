import Mathlib

/-! Exact weighted areas and component aggregation in the planar reflection proof. -/

namespace Bacher.PlanarWingMoments

open Set MeasureTheory

theorem affine_product_integral (c a u b l : ℝ) :
    (∫ x in (0:ℝ)..l, (c+a*x)*(u+b*x)) =
      c*u*l+(c*b+a*u)*l^2/2+a*b*l^3/3 := by
  let P (x : ℝ) := c*u*x+(c*b+a*u)*x^2/2+a*b*x^3/3
  have hP (x : ℝ) : HasDerivAt P ((c+a*x)*(u+b*x)) x := by
    let i := hasDerivAt_id x
    dsimp [P]
    convert! (((i.const_mul (c*u)).add (((i.pow 2).const_mul (c*b+a*u)).div_const 2)).add
      (((i.pow 3).const_mul (a*b)).div_const 3)) using 1
    simp [id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hP x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [P]

/-- A wing of concave width at least zero at its tip contains the chord triangle.
The moment estimate retains the x-weight. -/
theorem right_wing_moment {W : ℝ → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (hcv : ConcaveOn ℝ (Icc 0 p) W) (hcont : ContinuousOn W (Icc 0 p)) (hend : 0 ≤ W p) :
    W 0*p*(c+p/3)/2 ≤ ∫ x in (0:ℝ)..p, (c+x)*W x := by
  have chord (x : ℝ) (hx : x ∈ Icc 0 p) : W 0+(-W 0/p)*x ≤ W x := by
    obtain ⟨ha,hb⟩ := hx
    rcases ha.eq_or_lt with e|ha
    · simp [←e]
    rcases hb.eq_or_lt with e|hb
    · subst x
      simpa [div_mul_cancel₀ _ hp.ne'] using hend
    have h := hcv.slope_anti_adjacent (x := (0:ℝ)) (y := x) (z := p)
      (by exact ⟨le_rfl,hp.le⟩) (by exact ⟨hp.le,le_rfl⟩) ha hb
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)] at h
    apply le_of_mul_le_mul_right (a := p) _ hp
    field_simp
    nlinarith [mul_nonneg hend ha.le]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hp.le
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+1*x)*(W 0+(-W 0/p)*x)) by
      fun_prop) 0 p)
    (ContinuousOn.intervalIntegrable_of_Icc hp.le
      (show ContinuousOn (fun x : ℝ => (c+x)*W x) (Icc 0 p) from
        (continuous_const.add continuous_id).continuousOn.mul hcont))
    (fun x hx => by simpa using mul_le_mul_of_nonneg_left (chord x hx) (add_nonneg hc hx.1))
  rw [affine_product_integral] at hi
  convert hi using 1
  field_simp
  ring

/-- One mismatch interval contributes at most this to the absolute negative moment. -/
noncomputable def componentMoment (c l : ℝ) := c*l^2/2-l^3/6

theorem component_bound {w : ℝ → ℝ} {c l : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c)
    (hcont : ContinuousOn w (Icc 0 l)) (hw : ∀ x ∈ Icc 0 l, w x ≤ l-x) :
    (∫ x in (0:ℝ)..l, (c-x)*w x) ≤ componentMoment c l := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hl
    (ContinuousOn.intervalIntegrable_of_Icc hl
      (show ContinuousOn (fun x : ℝ => (c-x)*w x) (Icc 0 l) from
       (continuous_const.sub continuous_id).continuousOn.mul hcont))
    (Continuous.intervalIntegrable (show Continuous (fun x : ℝ => (c+(-1)*x)*(l+(-1)*x)) by
      fun_prop) 0 l)
    (fun x hx => by simpa [sub_eq_add_neg] using
      mul_le_mul_of_nonneg_left (hw x hx) (sub_nonneg.mpr (hx.2.trans hlc)))
  rw [affine_product_integral] at hi
  convert hi using 1
  unfold componentMoment
  ring

theorem component_superadditive {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ c) :
    componentMoment c a+componentMoment c b ≤ componentMoment c (a+b) := by
  unfold componentMoment
  nlinarith [mul_nonneg (mul_nonneg ha hb) (show 0 ≤ c-(a+b)/2 by linarith)]

end Bacher.PlanarWingMoments

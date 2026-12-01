import Mathlib

namespace Bacher.PlanarSliceCentroid

open Set MeasureTheory

private theorem slope_to_right {w : ℝ → ℝ} {d x y : ℝ}
    (hw : ConcaveOn ℝ (Icc 0 d) w) (hd : 0 ≤ w d)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y < d) :
    w x * (d-y) ≤ w y * (d-x) := by
  have A := hw.slope_anti_adjacent (x := x) (y := y) (z := d)
    (by constructor <;> linarith) (by constructor <;> linarith) hxy hy
  rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hxy)] at A
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hxy.le)]

/-- The centroid of a continuous nonnegative concave slice width on [0,d]
is at least one third of the way from the left support. -/
theorem first_moment_from_left {w : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hcv : ConcaveOn ℝ (Icc 0 d) w) (hend : 0 ≤ w d)
    (hw : ContinuousOn w (Icc 0 d)) :
    0 ≤ ∫ x in (0:ℝ)..d, (x-d/3)*w x := by
  let m := d/3
  let k := w m / (d-m)
  have hm : 0 < m := by dsimp [m]; positivity
  have hm' : m < d := by dsimp [m]; linarith
  have hk : k*(d-m)=w m := by
    dsimp [k]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hm'.ne')
  have point (x : ℝ) (hx : x ∈ Icc 0 d) :
      k*((x-m)*(d-x)) ≤ (x-m)*w x := by
    obtain ⟨hx,hxd⟩ := hx
    by_cases he : x=d
    · subst x
      simp only [sub_self,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr hm'.le) hend
    have hxe : x < d := lt_of_le_of_ne hxd he
    rcases lt_trichotomy x m with h|h|h
    · have A := slope_to_right hcv hend hx h hm'
      rw [←hk] at A
      have B : w x ≤ k*(d-x) :=
        (le_of_mul_le_mul_right (a := d-m) (by nlinarith only [A]) (sub_pos.mpr hm'))
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr B)]
    · simp [h]
    · have A := slope_to_right hcv hend hm.le h hxe
      rw [←hk] at A
      have B : k*(d-x) ≤ w x :=
        (le_of_mul_le_mul_right (a := d-m) (by nlinarith only [A]) (sub_pos.mpr hm'))
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr B)]
  have hcont : Continuous (fun x : ℝ => k*((x-m)*(d-x))) := by fun_prop
  have hmon := intervalIntegral.integral_mono_on (μ := volume) hd.le (hcont.intervalIntegrable 0 d)
    (ContinuousOn.intervalIntegrable_of_Icc hd.le
      (show ContinuousOn (fun x : ℝ => (x-m)*w x) (Icc 0 d) from
        (continuous_id.sub continuous_const).continuousOn.mul hw)) point
  have hzero : (∫ x in (0:ℝ)..d, (x-m)*(d-x))=0 := by
    have anti (t : ℝ) : HasDerivAt (fun x : ℝ => -x*(d-x)^2/3) ((t-m)*(d-t)) t := by
      dsimp [m]
      convert! (((hasDerivAt_id t).neg.mul
        (((hasDerivAt_const t d).sub (hasDerivAt_id t)).pow 2)).div_const 3) using 1
      simp [Pi.pow_apply,Pi.sub_apply,Pi.neg_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => anti x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [intervalIntegral.integral_const_mul,hzero,mul_zero] at hmon
  exact hmon

/-- A centroid abscissa defined by its zero first moment is at least d/3. -/
theorem support_distance {w : ℝ → ℝ} {d a : ℝ} (hd : 0 < d)
    (hcv : ConcaveOn ℝ (Icc 0 d) w) (hend : 0 ≤ w d)
    (hw : ContinuousOn w (Icc 0 d))
    (hmass : 0 < ∫ x in (0:ℝ)..d, w x)
    (hcenter : (∫ x in (0:ℝ)..d, (x-a)*w x)=0) : d/3 ≤ a := by
  have h := first_moment_from_left hd hcv hend hw
  have hi : IntervalIntegrable (fun x => (x-a)*w x) volume 0 d :=
    ContinuousOn.intervalIntegrable_of_Icc hd.le
      ((continuous_id.sub continuous_const).continuousOn.mul hw)
  have hj : IntervalIntegrable (fun x => (a-d/3)*w x) volume 0 d :=
    ContinuousOn.intervalIntegrable_of_Icc hd.le (continuousOn_const.mul hw)
  have e : (∫ x in (0:ℝ)..d, (x-d/3)*w x) =
      ∫ x in (0:ℝ)..d, ((x-a)*w x+(a-d/3)*w x) := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [e,intervalIntegral.integral_add hi hj,hcenter,intervalIntegral.integral_const_mul,
    zero_add] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hmass)

end Bacher.PlanarSliceCentroid

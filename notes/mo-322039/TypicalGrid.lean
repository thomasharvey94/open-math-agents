import Mathlib

/-! Transfer of a quadratic displacement approximation between two assignments
with the same output distribution, with a Taylor remainder for each. -/
namespace TypicalGrid
open MeasureTheory
noncomputable section

private theorem expand_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    ‖x-y‖^2=‖x‖^2+‖y‖^2-2*inner ℝ x y := by
  rw [norm_sub_sq_real]; ring

/-- After cancelling the common output potential, Taylor remainders cost at
most the Hessian bound times the combined quadratic transport costs. -/
theorem transfer {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Ω) (d e w : Ω → H) (py pt px : Ω → ℝ) (ξ : ℝ)
    (hd : Integrable (fun x => ‖d x‖^2) μ) (he : Integrable (fun x => ‖e x‖^2) μ)
    (hw : Integrable (fun x => ‖w x‖^2) μ)
    (hdw : Integrable (fun x => inner ℝ (d x) (w x)) μ)
    (hew : Integrable (fun x => inner ℝ (e x) (w x)) μ)
    (hy : Integrable py μ) (ht : Integrable pt μ)
    (hmarg : ∫ x, py x ∂μ = ∫ x, pt x ∂μ)
    (rd : ∀ x, py x-px x-inner ℝ (d x) (w x) ≤ ξ/2*‖d x‖^2)
    (re : ∀ x, -(ξ/2*‖e x‖^2) ≤ pt x-px x-inner ℝ (e x) (w x)) :
    (∫ x, ‖d x-w x‖^2 ∂μ) ≤ (∫ x, ‖e x-w x‖^2 ∂μ) +
      ((∫ x, ‖d x‖^2 ∂μ)-(∫ x, ‖e x‖^2 ∂μ)) + ξ*((∫ x, ‖d x‖^2 ∂μ)+(∫ x, ‖e x‖^2 ∂μ)) := by
  have hp (x : Ω) : 2*((inner ℝ (e x) (w x))-(inner ℝ (d x) (w x))) ≤
      ξ*(‖d x‖^2+‖e x‖^2)+2*(pt x-py x) := by
    linarith [rd x,re x]
  have h := integral_mono ((hew.sub hdw).const_mul 2)
    (((hd.add he).const_mul ξ).add ((ht.sub hy).const_mul 2)) hp
  have hsum : Integrable (fun x => ξ*(‖d x‖^2+‖e x‖^2)) μ := (hd.add he).const_mul ξ
  have hpot : Integrable (fun x => 2*(pt x-py x)) μ := (ht.sub hy).const_mul 2
  change (∫ x, 2*(inner ℝ (e x) (w x)-inner ℝ (d x) (w x)) ∂μ) ≤
    ∫ x, ξ*(‖d x‖^2+‖e x‖^2)+2*(pt x-py x) ∂μ at h
  rw [integral_add hsum hpot,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub hew hdw,integral_sub ht hy,integral_add hd he,hmarg] at h
  have sqexpand (z : Ω → H) (hz : Integrable (fun x => ‖z x‖^2) μ)
      (hzw : Integrable (fun x => inner ℝ (z x) (w x)) μ) :
      (∫ x, ‖z x-w x‖^2 ∂μ)=(∫ x, ‖z x‖^2 ∂μ)+(∫ x, ‖w x‖^2 ∂μ)-
        2*(∫ x, inner ℝ (z x) (w x) ∂μ) := by
    have ha : Integrable (fun x => ‖z x‖^2+‖w x‖^2) μ := hz.add hw
    have hb : Integrable (fun x => 2*inner ℝ (z x) (w x)) μ := hzw.const_mul 2
    simp only [expand_sq]
    rw [integral_sub ha hb,integral_add hz hw,integral_const_mul]
  rw [sqexpand d hd hdw,sqexpand e he hew]
  linarith

/-- A consequence of pairwise monotonicity at a midpoint, used to localize
all matched sites, including deterministic edge and corner sites. -/
theorem midpoint_displacement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v a w : H) (h : 0 ≤ inner ℝ a (a+w-v)) (hmid : ‖a-(1/2:ℝ)•v‖ ≤ ‖v‖/8) :
    (3/8:ℝ)*‖v‖ ≤ ‖w‖ := by
  have hb : ‖a‖ ≤ (5/8:ℝ)*‖v‖ := by
    calc
      ‖a‖ = ‖(a-(1/2:ℝ)•v)+(1/2:ℝ)•v‖ := by congr 1; abel
      _ ≤ ‖a-(1/2:ℝ)•v‖+‖(1/2:ℝ)•v‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]; linarith
  have hm := mul_self_le_mul_self (norm_nonneg _) hmid
  rw [←sq,expand_sq,norm_smul,real_inner_smul_right] at hm
  simp only [Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))] at hm
  rw [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq] at h
  have hc := real_inner_le_norm a w
  rcases eq_or_lt_of_le (norm_nonneg v) with hz|hz
  · rw [←hz]; simp
  · have hu := mul_le_mul_of_nonneg_right hb (norm_nonneg w)
    nlinarith

end
end TypicalGrid

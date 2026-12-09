import UnequalClipping

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SharpClipping

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

private theorem standardize {s : ℝ≥0} (hs : s ≠ 0) (hX : HasLaw X (gaussianReal 0 (s^2)) μ) :
    HasLaw (fun ω => (s : ℝ)⁻¹ * X ω) (gaussianReal 0 1) μ := by
  have hr : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hv : (NNReal.mk (((s : ℝ)⁻¹)^2) (sq_nonneg _) * s^2 : NNReal) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow, NNReal.coe_one]
    field_simp
  simpa only [mul_zero, hv] using gaussianReal_const_mul hX ((s : ℝ)⁻¹)

/-- A statement directly in the units of the specified Gaussian marginal
laws, allowing zero variance and separate finite clipping levels. -/
theorem gaussian_marginal_bound (s r : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : HasLaw X (gaussianReal 0 (s^2)) μ) (hY : HasLaw Y (gaussianReal 0 (r^2)) μ) :
    |∫ ω, mixed a b (X ω) (Y ω) ∂μ| ≤ ∫ z, mixed a b (s*z) (r*z) ∂gaussianReal 0 1 := by
  have ca : clip 0 a = 0 := by simp [clip, ha, neg_nonpos.mpr ha]
  have cb : clip 0 b = 0 := by simp [clip, hb, neg_nonpos.mpr hb]
  by_cases hs : s = 0
  · subst s
    have hz : HasLaw X (Measure.dirac 0) μ := by simpa using hX
    have hr : (fun ω => mixed a b (X ω) (Y ω)) =ᵐ[μ] (fun _ => 0) :=
      hz.ae_eq_of_dirac.mono fun ω hx => by simp [mixed, hx, ca]
    rw [integral_congr_ae hr]
    simp [mixed, ca]
  by_cases hr : r = 0
  · subst r
    have hz : HasLaw Y (Measure.dirac 0) μ := by simpa using hY
    have hzero : (fun ω => mixed a b (X ω) (Y ω)) =ᵐ[μ] (fun _ => 0) :=
      hz.ae_eq_of_dirac.mono fun ω hy => by simp [mixed, hy, cb]
    rw [integral_congr_ae hzero]
    simp [mixed, cb]
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hr)
  have h := unequal_gaussian hs' hr' ha hb (standardize hs hX) (standardize hr hY)
  simpa [← mul_assoc, hs'.ne', hr'.ne'] using h

theorem gaussian_product_expectation_bound (s r : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : HasLaw X (gaussianReal 0 (s^2)) μ) (hY : HasLaw Y (gaussianReal 0 (r^2)) μ) :
    |(∫ ω, X ω * Y ω ∂μ) - ∫ ω, clip (X ω) a * clip (Y ω) b ∂μ| ≤
      ∫ z, mixed a b (s*z) (r*z) ∂gaussianReal 0 1 := by
  have idLaw (ν : Measure ℝ) : HasLaw (id : ℝ → ℝ) ν ν :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hx := ((idLaw _).identDistrib hX).memLp_snd (memLp_id_gaussianReal' 2 (by norm_num))
  have hy := ((idLaw _).identDistrib hY).memLp_snd (memLp_id_gaussianReal' 2 (by norm_num))
  have cx := (clip_lipschitz a).comp_memLp (by simp [clip, ha, neg_nonpos.mpr ha]) hx
  have cy := (clip_lipschitz b).comp_memLp (by simp [clip, hb, neg_nonpos.mpr hb]) hy
  have eq : (∫ ω, mixed a b (X ω) (Y ω) ∂μ) = (∫ ω, X ω * Y ω ∂μ) -
      ∫ ω, clip (X ω) a * clip (Y ω) b ∂μ := integral_sub (hx.integrable_mul hy) (cx.integrable_mul cy)
  rw [← eq]
  exact gaussian_marginal_bound s r ha hb hX hY

end SharpClipping

#print axioms SharpClipping.gaussian_marginal_bound
#print axioms SharpClipping.gaussian_product_expectation_bound

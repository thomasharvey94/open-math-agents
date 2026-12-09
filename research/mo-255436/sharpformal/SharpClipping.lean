import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SharpClipping

noncomputable def clip (x t : ℝ) := max (-t) (min x t)
noncomputable def deficit (t x : ℝ) := x^2 - (clip x t)^2
noncomputable def residual (t x y : ℝ) := x*y - clip x t * clip y t

theorem clip_odd {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : clip (-x) t = -clip x t := by
  grind [clip]

theorem clip_lipschitz (t : ℝ) : LipschitzWith 1 (fun x => clip x t) :=
  (LipschitzWith.id.min_const t).const_max (-t)

theorem pointwise {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    2 * |residual t x y| ≤ deficit t x + deficit t y := by
  have contract (u v : ℝ) : (clip u t - clip v t)^2 ≤ (u-v)^2 := by
    apply sq_le_sq.mpr
    simpa [Real.dist_eq] using (clip_lipschitz t).dist_le_mul u v
  have hsub := contract x y
  have hadd := contract x (-y)
  rw [clip_odd ht] at hadd
  by_cases h : 0 ≤ residual t x y
  · rw [abs_of_nonneg h]
    dsimp [residual, deficit]
    nlinarith
  · rw [abs_of_nonpos (le_of_not_ge h)]
    dsimp [residual, deficit]
    nlinarith

theorem deficit_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ deficit t x := by
  linarith [pointwise ht x x, abs_nonneg (residual t x x)]

private theorem deficit_continuous (t : ℝ) : Continuous (deficit t) := by
  exact (continuous_id.pow 2).sub ((clip_lipschitz t).continuous.pow 2)

theorem sample_bound {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) (x y : ι → ℝ) :
    2 * |∑ i, residual t (x i) (y i)| ≤ (∑ i, deficit t (x i)) + ∑ i, deficit t (y i) := by
  calc
    _ ≤ 2 * ∑ i, |residual t (x i) (y i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ i, 2 * |residual t (x i) (y i)| := Finset.mul_sum ..
    _ ≤ ∑ i, (deficit t (x i) + deficit t (y i)) :=
      Finset.sum_le_sum (fun i _ => pointwise ht (x i) (y i))
    _ = _ := Finset.sum_add_distrib

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

theorem deficit_integrable {t : ℝ} (ht : 0 ≤ t) (hX : MemLp X 2 μ) :
    Integrable (fun ω => deficit t (X ω)) μ := by
  apply hX.integrable_sq.mono' ((deficit_continuous t).comp_aestronglyMeasurable hX.aestronglyMeasurable)
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (deficit_nonneg ht _)]
    exact sub_le_self _ (sq_nonneg _)

/-- The average of the two marginal losses bounds the product loss for every coupling. -/
theorem any_coupling {t : ℝ} (ht : 0 ≤ t) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |∫ ω, residual t (X ω) (Y ω) ∂μ| ≤
      ((∫ ω, deficit t (X ω) ∂μ) + ∫ ω, deficit t (Y ω) ∂μ) / 2 := by
  let r (ω : Ω) := residual t (X ω) (Y ω)
  let g (ω : Ω) := (deficit t (X ω) + deficit t (Y ω)) / 2
  have hx := deficit_integrable ht hX
  have hy := deficit_integrable ht hY
  have hg : Integrable g μ := (hx.add hy).div_const 2
  have bound (ω) : |r ω| ≤ g ω := by
    dsimp [r,g]
    linarith [pointwise ht (X ω) (Y ω)]
  have hr : Integrable r μ := by
    apply hg.mono' ?_ (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using bound ω)
    exact (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable).sub
      (((clip_lipschitz t).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).mul
       ((clip_lipschitz t).continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable))
  calc
    |∫ ω, r ω ∂μ| ≤ ∫ ω, |r ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, g ω ∂μ := integral_mono hr.abs hg bound
    _ = _ := by dsimp [g]; rw [integral_div, integral_add hx hy]

theorem same_marginal {t : ℝ} (ht : 0 ≤ t) (hX : MemLp X 2 μ)
    (law : IdentDistrib X Y μ μ) :
    |∫ ω, residual t (X ω) (Y ω) ∂μ| ≤ ∫ ω, deficit t (X ω) ∂μ := by
  have eq : (∫ ω, deficit t (X ω) ∂μ) = ∫ ω, deficit t (Y ω) ∂μ :=
    (law.comp (deficit_continuous t).measurable).integral_eq
  have h := any_coupling ht hX (law.memLp_snd hX)
  linarith

theorem residual_expectation {t : ℝ} (ht : 0 ≤ t) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, residual t (X ω) (Y ω) ∂μ) = (∫ ω, X ω * Y ω ∂μ) -
      ∫ ω, clip (X ω) t * clip (Y ω) t ∂μ := by
  have hzero : clip 0 t = 0 := by simp [clip, ht, neg_nonpos.mpr ht]
  have cx := (clip_lipschitz t).comp_memLp hzero hX
  have cy := (clip_lipschitz t).comp_memLp hzero hY
  exact integral_sub (hX.integrable_mul hY) (cx.integrable_mul cy)

private theorem id_law (ν : Measure ℝ) : HasLaw (id : ℝ → ℝ) ν ν :=
  ⟨measurable_id.aemeasurable, Measure.map_id⟩

theorem bound_for_law (ν : Measure ℝ) (hν : MemLp (id : ℝ → ℝ) 2 ν)
    {t : ℝ} (ht : 0 ≤ t) (hX : HasLaw X ν μ) (hY : HasLaw Y ν μ) :
    |∫ ω, residual t (X ω) (Y ω) ∂μ| ≤ ∫ x, deficit t x ∂ν := by
  have xId := hX.identDistrib (id_law ν)
  have h := same_marginal ht (xId.symm.memLp_snd hν) (hX.identDistrib hY)
  exact h.trans_eq (xId.comp (deficit_continuous t).measurable).integral_eq

theorem product_expectation_bound (ν : Measure ℝ) (hν : MemLp (id : ℝ → ℝ) 2 ν)
    {t : ℝ} (ht : 0 ≤ t) (hX : HasLaw X ν μ) (hY : HasLaw Y ν μ) :
    |(∫ ω, X ω * Y ω ∂μ) - ∫ ω, clip (X ω) t * clip (Y ω) t ∂μ| ≤
      ∫ x, deficit t x ∂ν := by
  have hx := ((id_law ν).identDistrib hX).memLp_snd hν
  have hy := ((id_law ν).identDistrib hY).memLp_snd hν
  rw [← residual_expectation ht hx hy]
  exact bound_for_law ν hν ht hX hY

/-- A common finite-second-moment law always admits the positive endpoint.
A law invariant under reflection also admits the negative endpoint. -/
theorem exact_endpoints (ν : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (HasLaw (id : ℝ → ℝ) ν ν ∧ (∫ x, residual t x x ∂ν) = ∫ x, deficit t x ∂ν) ∧
    ((ν.map (fun x => -x) = ν) →
      HasLaw (fun x => -x) ν ν ∧ (∫ x, residual t x (-x) ∂ν) = -(∫ x, deficit t x ∂ν)) := by
  constructor
  · exact ⟨id_law ν, by simp only [residual, deficit, pow_two]⟩
  · intro h
    refine ⟨⟨measurable_neg.aemeasurable,h⟩, ?_⟩
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [residual,clip_odd ht,deficit]; ring

theorem gaussian_bound (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (hX : HasLaw X (gaussianReal 0 v) μ) (hY : HasLaw Y (gaussianReal 0 v) μ) :
    |∫ ω, residual t (X ω) (Y ω) ∂μ| ≤ ∫ x, deficit t x ∂gaussianReal 0 v :=
  bound_for_law _ (memLp_id_gaussianReal' 2 (by norm_num)) ht hX hY

theorem gaussian_endpoints (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    let ν := gaussianReal 0 v
    (HasLaw (id : ℝ → ℝ) ν ν ∧ (∫ x, residual t x x ∂ν) = ∫ x, deficit t x ∂ν) ∧
      (HasLaw (fun x => -x) ν ν ∧ (∫ x, residual t x (-x) ∂ν) = -(∫ x, deficit t x ∂ν)) := by
  have ep := exact_endpoints (gaussianReal 0 v) ht
  exact ⟨ep.1, ep.2 (by simp [gaussianReal_map_neg])⟩

end SharpClipping

#print axioms SharpClipping.any_coupling
#print axioms SharpClipping.bound_for_law
#print axioms SharpClipping.exact_endpoints
#print axioms SharpClipping.gaussian_bound
#print axioms SharpClipping.gaussian_endpoints
#print axioms SharpClipping.product_expectation_bound

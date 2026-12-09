import SharpClipping

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SharpClipping.Fixed

noncomputable def central (t : ℝ) : Set ℝ := {x | |x| ≤ t}
noncomputable def flip (t x : ℝ) := if |x| ≤ t then -x else x
noncomputable def coreEnergy (ν : Measure ℝ) (t : ℝ) :=
  ∫ x, (central t).indicator (fun z => z^2) x ∂ν
noncomputable def moment (ν : Measure ℝ) := ∫ x, x^2 ∂ν

private theorem central_meas (t : ℝ) : MeasurableSet (central t) :=
  measurableSet_le measurable_abs measurable_const

private theorem flip_meas (t : ℝ) : Measurable (flip t) :=
  Measurable.ite (central_meas t) measurable_neg measurable_id

private theorem flip_preserves (ν : Measure ℝ) (sym : ν.map (fun x => -x) = ν) (t : ℝ) :
    ν.map (flip t) = ν := by
  let S := central t
  have hs : MeasurableSet S := central_meas t
  have pre : (fun x : ℝ => -x) ⁻¹' S = S := by ext; simp [S, central]
  have hneg : (ν.restrict S).map (fun x => -x) = ν.restrict S := by
    have h := Measure.restrict_map (μ := ν) measurable_neg hs
    simpa only [sym, pre] using h.symm
  have inside : (ν.restrict S).map (flip t) = (ν.restrict S).map (fun x => -x) :=
    Measure.map_congr ((ae_restrict_mem hs).mono (fun x hx => if_pos hx))
  have outside : (ν.restrict Sᶜ).map (flip t) = (ν.restrict Sᶜ).map id :=
    Measure.map_congr ((ae_restrict_mem hs.compl).mono (fun x hx => if_neg hx))
  calc
    ν.map (flip t) = (ν.restrict S + ν.restrict Sᶜ).map (flip t) := by
      rw [Measure.restrict_add_restrict_compl hs]
    _ = _ := by rw [Measure.map_add _ _ (flip_meas t), inside, outside, hneg, Measure.map_id,
      Measure.restrict_add_restrict_compl hs]

private noncomputable def graph (ν : Measure ℝ) (f : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  ν.map (fun x => (x,f x))

private theorem graphMeas (f : ℝ → ℝ) (hf : Measurable f) : Measurable (fun x => (x,f x)) :=
  measurable_id.prodMk hf

private noncomputable def pairLaw (ν : Measure ℝ) (t p : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1-p) • graph ν id + ENNReal.ofReal p • graph ν (flip t)

private theorem pair_marginals (ν : Measure ℝ) (sym : ν.map (fun x => -x) = ν)
    (t p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    HasLaw Prod.fst ν (pairLaw ν t p) ∧ HasLaw Prod.snd ν (pairLaw ν t p) := by
  have weights : ENNReal.ofReal (1-p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp, sub_add_cancel, ENNReal.ofReal_one]
  have fst (f : ℝ → ℝ) (hf : Measurable f) : (graph ν f).map Prod.fst = ν := by
    rw [graph, Measure.map_map measurable_fst (graphMeas f hf)]
    exact Measure.map_id
  have snd (f : ℝ → ℝ) (hf : Measurable f) : (graph ν f).map Prod.snd = ν.map f := by
    rw [graph, Measure.map_map measurable_snd (graphMeas f hf)]; rfl
  constructor
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [pairLaw, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      fst _ measurable_id, fst _ (flip_meas t), ← add_smul, weights, one_smul]
  · refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [pairLaw, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      snd _ measurable_id, snd _ (flip_meas t), Measure.map_id, flip_preserves ν sym,
      ← add_smul, weights, one_smul]

private theorem pair_integral (ν : Measure ℝ) (t p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (g : ℝ × ℝ → ℝ) (hg : Measurable g)
    (h₀ : Integrable (fun x => g (x,x)) ν) (h₁ : Integrable (fun x => g (x, flip t x)) ν) :
    (∫ z, g z ∂pairLaw ν t p) = (1-p) * (∫ x, g (x,x) ∂ν) + p * ∫ x, g (x,flip t x) ∂ν := by
  have left : Integrable g (graph ν id) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_id.prodMk measurable_id).aemeasurable).mpr h₀
  have right : Integrable g (graph ν (flip t)) :=
    (integrable_map_measure hg.aestronglyMeasurable (measurable_id.prodMk (flip_meas t)).aemeasurable).mpr h₁
  rw [pairLaw, integral_add_measure (left.smul_measure ENNReal.ofReal_ne_top)
      (right.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp'), ENNReal.toReal_ofReal hp]
  unfold graph
  rw [integral_map (graphMeas id measurable_id).aemeasurable hg.aestronglyMeasurable,
    integral_map (graphMeas (flip t) (flip_meas t)).aemeasurable hg.aestronglyMeasurable]
  rfl

private theorem flip_product (t x : ℝ) :
    x * flip t x = x^2 - 2 * (central t).indicator (fun z => z^2) x := by
  by_cases hx : |x| ≤ t <;> simp [flip, central, hx] <;> ring

private theorem flip_residual (t x : ℝ) :
    residual t x (flip t x) = deficit t x := by
  by_cases h : |x| ≤ t
  · obtain ⟨hl,hr⟩ := abs_le.mp h
    have hx : clip x t = x := by simp [clip, min_eq_left hr, max_eq_right hl]
    have ht := (abs_nonneg x).trans h
    simp [residual, deficit, flip, h, clip_odd ht, hx, pow_two]
  · simp [residual, deficit, flip, h, pow_two]

/-- All prescribed product moments in [M−2A,M] attain clipped product
moment α−D. Here M is the second moment, A its contribution on |x|≤t,
and D the marginal clipping deficit. -/
theorem attainable_at_fixed_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sym : ν.map (fun x => -x) = ν) (hν : MemLp (id : ℝ → ℝ) 2 ν)
    (t α : ℝ) (ht : 0 ≤ t) (hlo : moment ν - 2 * coreEnergy ν t ≤ α) (hhi : α ≤ moment ν) :
    ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧ HasLaw Prod.fst ν P ∧ HasLaw Prod.snd ν P ∧
      (∫ z, z.1*z.2 ∂P) = α ∧
      (∫ z, clip z.1 t * clip z.2 t ∂P) = α - ∫ x, deficit t x ∂ν := by
  let A := coreEnergy ν t
  let M := moment ν
  have hA : 0 ≤ A := integral_nonneg (fun x => Set.indicator_nonneg (fun y _ => sq_nonneg y) x)
  obtain ⟨p,hp,hp',target⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ M-2*p*A = α := by
    by_cases hz : A = 0
    · exact ⟨0, by norm_num, by norm_num, by change M-2*A ≤ α at hlo; change α ≤ M at hhi; grind⟩
    · have pos : 0 < 2*A := by positivity
      refine ⟨(M-α)/(2*A), div_nonneg (sub_nonneg.mpr hhi) pos.le, ?_, ?_⟩
      · apply (div_le_one pos).mpr
        change M-2*A ≤ α at hlo
        linarith
      · field_simp
        ring
  let P := pairLaw ν t p
  obtain ⟨hx,hy⟩ := pair_marginals ν sym t p hp hp'
  have prob : IsProbabilityMeasure P := ⟨by
    have h := congrArg (fun m : Measure ℝ => m Set.univ) hx.map_eq
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h⟩
  refine ⟨P, prob, hx, hy, ?_⟩
  have sqInt : Integrable (fun x : ℝ => x^2) ν := hν.integrable_sq
  have bandInt := sqInt.indicator (central_meas t)
  have hmul : (∫ z, z.1*z.2 ∂P) = α := by
    have h := pair_integral ν t p hp hp' (fun z => z.1*z.2) (by fun_prop)
      (by simpa only [sq] using sqInt) (by
        simp_rw [flip_product]
        exact sqInt.sub (bandInt.const_mul 2))
    change (∫ z, z.1*z.2 ∂P) = _ at h
    rw [h]
    simp only [← sq, flip_product, integral_sub sqInt (bandInt.const_mul 2), integral_const_mul]
    change (1-p)*M + p*(M-2*A) = α
    linarith
  refine ⟨hmul, ?_⟩
  have idLaw : HasLaw (id : ℝ → ℝ) ν ν := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ix := (idLaw.identDistrib hx).memLp_snd hν
  have iy := (idLaw.identDistrib hy).memLp_snd hν
  have dInt : Integrable (deficit t) ν := deficit_integrable ht hν
  have d (x : ℝ) : residual t x x = deficit t x := by simp [residual, deficit, pow_two]
  have hc : Continuous (fun z : ℝ × ℝ => residual t z.1 z.2) :=
    (continuous_fst.mul continuous_snd).sub (((clip_lipschitz t).continuous.comp continuous_fst).mul
      ((clip_lipschitz t).continuous.comp continuous_snd))
  have h := pair_integral ν t p hp hp' _ hc.measurable
    (by simpa only [d] using dInt) (by simpa only [flip_residual] using dInt)
  change (∫ z, residual t z.1 z.2 ∂P) = _ at h
  rw [residual_expectation ht ix iy, hmul] at h
  simp only [d, flip_residual] at h
  linarith

/-- All clipped product moments among probability couplings with a prescribed raw moment. -/
def clippedValues (ν : Measure ℝ) (t α : ℝ) : Set ℝ :=
  {c | ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧ HasLaw Prod.fst ν P ∧ HasLaw Prod.snd ν P ∧
    (∫ z, z.1*z.2 ∂P) = α ∧ (∫ z, clip z.1 t * clip z.2 t ∂P) = c}

theorem least_clipped_value (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sym : ν.map (fun x => -x) = ν) (hν : MemLp (id : ℝ → ℝ) 2 ν)
    (t α : ℝ) (ht : 0 ≤ t) (hlo : moment ν-2*coreEnergy ν t ≤ α) (hhi : α ≤ moment ν) :
    IsLeast (clippedValues ν t α) (α - ∫ x, deficit t x ∂ν) := by
  refine ⟨attainable_at_fixed_moment ν sym hν t α ht hlo hhi, ?_⟩
  rintro c ⟨P, _, hx, hy, hm, hc⟩
  have h := product_expectation_bound ν hν ht hx hy
  change |(∫ z, z.1*z.2 ∂P) - ∫ z, clip z.1 t * clip z.2 t ∂P| ≤ _ at h
  rw [hm, hc] at h
  linarith [le_abs_self (α-c)]

theorem standard_gaussian_least (t ρ : ℝ) (ht : 0 ≤ t)
    (hl : 1-2*coreEnergy (gaussianReal 0 1) t ≤ ρ) (hr : ρ ≤ 1) :
    IsLeast (clippedValues (gaussianReal 0 1) t ρ) (ρ - ∫ x, deficit t x ∂gaussianReal 0 1) := by
  have hm : moment (gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa [moment] using hv
  exact least_clipped_value _ (by simp [gaussianReal_map_neg])
    (memLp_id_gaussianReal' 2 (by norm_num)) t ρ ht (by simpa [hm] using hl) (by simpa [hm] using hr)

end SharpClipping.Fixed

#print axioms SharpClipping.Fixed.attainable_at_fixed_moment
#print axioms SharpClipping.Fixed.least_clipped_value
#print axioms SharpClipping.Fixed.standard_gaussian_least

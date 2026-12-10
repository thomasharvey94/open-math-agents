import OMAStatements.S_mo_448933

namespace DiffusionBayes
open MeasureTheory ProbabilityTheory Set OMA.S_mo_448933
open scoped ENNReal NNReal

private lemma likelihood_meas {m : ℕ} : Measurable (Function.uncurry (@likelihood m)) := by
  unfold Function.uncurry likelihood
  fun_prop

private lemma likelihood_pos {m : ℕ} (p y : Readings m) : 0 < likelihood p y :=
  ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => gaussianPDFReal_pos (p i) 1 (y i) one_ne_zero)

private lemma likelihood_le {m : ℕ} (p y : Readings m) : likelihood p y ≤ 1 := by
  have hnorm : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have hpdf (i : Fin m) : gaussianPDFReal (p i) 1 (y i) ≤ 1 := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
    have hx : Real.exp (-(y i-p i)^2/2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hnorm)
      (Real.exp_nonneg _)).trans (by simpa using hx)
  exact (ENNReal.ofReal_le_one.mpr (Finset.prod_le_one
    (fun i _ => gaussianPDFReal_nonneg _ _ _) (fun i _ => hpdf i)))

private lemma density_integral {m : ℕ} (p : Readings m) : (∫⁻ y, likelihood p y) = 1 := by
  have hi : Integrable (fun y : Readings m => ∏ i, gaussianPDFReal (p i) 1 (y i)) volume :=
    Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (p i) 1)
  unfold likelihood
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y =>
    Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))),
    integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one]

variable {A : Type*} [MeasurableSpace A] (π : Measure A) [IsProbabilityMeasure π]

private lemma ev_bounds {w : A → ℝ≥0∞} (hw : Measurable w) (hp : ∀ a, 0 < w a)
    (hle : ∀ a, w a ≤ 1) : 0 < evidence π w ∧ evidence π w ≤ 1 := by
  constructor
  · unfold evidence
    rw [lintegral_pos_iff_support hw, show Function.support w = univ from
      eq_univ_of_forall (fun x => (hp x).ne')]
    simp
  · exact (lintegral_mono hle).trans (by simp)

omit [IsProbabilityMeasure π] in
private lemma post_apply (w : A → ℝ≥0∞) {s : Set A} (hs : MeasurableSet s) :
    posterior π w s = (evidence π w)⁻¹ * ∫⁻ a in s, w a ∂π := by
  simp [OMA.S_mo_448933.posterior,Measure.smul_apply,withDensity_apply _ hs]

omit [IsProbabilityMeasure π] in
private lemma posterior_mono {w v : A → ℝ≥0∞} (c : ℝ≥0)
    (hw0 : evidence π w ≠ 0) (hwt : evidence π w ≠ ⊤)
    (hv0 : evidence π v ≠ 0) (hvt : evidence π v ≠ ⊤)
    (hcmp : ∀ a, v a ≤ c*w a ∧ w a ≤ c*v a) {s : Set A} (hs : MeasurableSet s) :
    posterior π v s ≤ (c : ℝ≥0∞)^2 * posterior π w s := by
  have bound (ν : Measure A) {l h : A → ℝ≥0∞} (hcmp : ∀ x, l x ≤ c*h x) :
      (∫⁻ x, l x ∂ν) ≤ c * ∫⁻ x, h x ∂ν :=
    (lintegral_mono hcmp).trans_eq (lintegral_const_mul' _ _ ENNReal.coe_ne_top)
  have hb : evidence π w ≤ c * evidence π v := bound π fun a => (hcmp a).2
  have hmass := bound (π.restrict s) (fun a => (hcmp a).1)
  have hinv : (evidence π v)⁻¹ ≤ c * (evidence π w)⁻¹ := by
    calc
      _ = (evidence π v)⁻¹ * evidence π w * (evidence π w)⁻¹ :=
        (ENNReal.mul_inv_cancel_right hw0 hwt).symm
      _ ≤ (evidence π v)⁻¹ * (c * evidence π v) * (evidence π w)⁻¹ := by gcongr
      _ = _ := by rw [← mul_left_comm, ENNReal.inv_mul_cancel hv0 hvt, mul_one]
  rw [post_apply π _ hs,post_apply π _ hs]
  calc
    _ ≤ ((c : ℝ≥0∞) * (evidence π w)⁻¹) * (c * ∫⁻ a in s, w a ∂π) :=
      mul_le_mul' hinv hmass
    _ = _ := by ring

end DiffusionBayes

open MeasureTheory ProbabilityTheory Set OMA.S_mo_448933 DiffusionBayes
open scoped ENNReal NNReal

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A U _ _ _ μ _ T solve m sensor W hT hsolve hsensor
  let G := fun a => W (sensor (solve a))
  let π := μ.map T
  let L := fun y a => likelihood (G a) y
  have hG : Measurable G := W.continuous.measurable.comp (hsensor.comp hsolve)
  have hjoint : Measurable (fun ay : A × Readings m => L ay.2 ay.1) := by
    change Measurable (Function.uncurry (@likelihood m) ∘
      fun ay : A × Readings m => (G ay.1,ay.2))
    exact (likelihood_meas (m := m)).comp ((hG.comp measurable_fst).prodMk measurable_snd)
  have hL (y : Readings m) : Measurable (L y) := by
    change Measurable (Function.uncurry (@likelihood m) ∘ fun a => (G a,y))
    exact (likelihood_meas (m := m)).comp (hG.prodMk measurable_const)
  let _ : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hev y := ev_bounds π (hL y) (fun a => likelihood_pos (G a) y) (fun a => likelihood_le (G a) y)
  have htop y : evidence π (L y) ≠ ⊤ := ((hev y).2.trans_lt ENNReal.one_lt_top).ne
  refine ⟨fun a => density_integral (G a), ?_, ?_, ?_⟩
  · intro y
    refine ⟨(hev y).1,(hev y).2,⟨?_⟩,?_,?_⟩
    · rw [post_apply π _ MeasurableSet.univ,Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel (hev y).1.ne' (htop y)
    · ext s hs
      rw [Measure.map_apply hT hs,post_apply μ _ (hT hs),post_apply π _ hs]
      change _ = (∫⁻ a, L y a ∂(μ.map T))⁻¹ * ∫⁻ a in s, L y a ∂(μ.map T)
      rw [lintegral_map (hL y) hT,setLIntegral_map hs (hL y) hT]
      rfl
    · intro s
      have hpos : {a | L y a ≠ 0} = univ := eq_univ_of_forall
        (fun a => (likelihood_pos (G a) y).ne')
      change ((evidence π (L y))⁻¹ • π.withDensity (L y)) s = 0 ↔ π s = 0
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero, withDensity_apply_eq_zero (hL y), hpos,
        univ_inter]
      simp [htop y]
  · intro s hs
    constructor
    · have hme : Measurable (fun y => evidence π (L y)) := hjoint.lintegral_prod_left'
      have hms : Measurable (fun y => ∫⁻ a in s, L y a ∂π) := hjoint.lintegral_prod_left'
      change Measurable (fun y => OMA.S_mo_448933.posterior π (L y) s)
      simp_rw [post_apply π _ hs]
      exact hme.inv.mul hms
    · intro B hB
      have hzc : Measurable (fun zy : Z × Readings m => L zy.2 (T zy.1)) := by
        change Measurable ((fun ay : A × Readings m => L ay.2 ay.1) ∘
          fun zy : Z × Readings m => (T zy.1, zy.2))
        exact hjoint.comp ((hT.comp measurable_fst).prodMk measurable_snd)
      change (∫⁻ z in T ⁻¹' s, ∫⁻ y in B, L y (T z) ∂volume ∂μ) =
        ∫⁻ y in B, evidence π (L y) * OMA.S_mo_448933.posterior π (L y) s
      rw [lintegral_lintegral_swap (μ := μ.restrict (T ⁻¹' s))
        (ν := volume.restrict B) (f := fun z y => L y (T z)) hzc.aemeasurable]
      apply lintegral_congr
      intro y
      rw [post_apply π _ hs, ENNReal.mul_inv_cancel_left (hev y).1.ne' (htop y)]
      exact (setLIntegral_map hs (hL y) hT).symm
  · intro y G' hG' c hc s hs
    let v := fun a => likelihood (G' a) y
    have hv : Measurable v := by
      change Measurable (Function.uncurry (@likelihood m) ∘ fun a => (G' a,y))
      exact (likelihood_meas (m := m)).comp (hG'.prodMk measurable_const)
    have hb := ev_bounds π hv (fun a => likelihood_pos (G' a) y) (fun a => likelihood_le (G' a) y)
    exact posterior_mono π c (hev y).1.ne' (htop y) hb.1.ne' (hb.2.trans_lt ENNReal.one_lt_top).ne hc hs

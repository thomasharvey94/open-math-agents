import OMAStatements.S_mo_255436
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OMA.S_mo_255436 MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private noncomputable def φ (x : ℝ) := gaussianPDFReal 0 1 x

private lemma φ_formula (x : ℝ) :
    φ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ) * x ^ 2) := by
  rw [φ, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma φ_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1/2 : ℝ))).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  have hf : φ = fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1/2 : ℝ) * y ^ 2) := funext φ_formula
  rw [hf]
  convert! h using 1
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma integrable_moments (p : ℕ) : Integrable (fun x : ℝ => x ^ p * φ x) := by
  have hp : 0 ≤ (p : ℝ) := by positivity
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (show (-1:ℝ) < (p:ℝ) by linarith)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  exact h.congr (ae_of_all _ fun x => by dsimp; rw [φ_formula, Real.rpow_natCast]; ring)

private lemma gaussian_tail_square (a : ℝ) :
    (∫ x in Ioi a, (x-a)^2 * φ x) = (1+a^2) * tail a - a * φ a := by
  have h0 := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi a)
  change IntegrableOn φ (Ioi a) at h0
  have h1 : Tendsto φ atTop (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ) < 1/2)
      0).mono_left (show atTop ≤ cocompact ℝ by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
    have hh : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ) * x^2))
        atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul, mul_zero] using h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact hh.congr' (Eventually.of_forall fun x => (φ_formula x).symm)
  have h2 : Tendsto (fun x : ℝ => x * φ x) atTop (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by norm_num : (0:ℝ) < 1/2)
      1).mono_left (show atTop ≤ cocompact ℝ by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
    apply ((by simpa only [mul_zero] using h.const_mul (Real.sqrt (2 * Real.pi))⁻¹ :
      Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ (1 : ℝ) *
        Real.exp (-(1/2 : ℝ) * x^2))) atTop (𝓝 0))).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one, abs_of_nonneg hx, φ_formula]
    ring
  let F (x : ℝ) := -(x * φ x) + 2*a * φ x
  let D (x : ℝ) := -(φ x - x^2 * φ x) - (2*a) * (x * φ x)
  have hm1 : IntegrableOn (fun x => x * φ x) (Ioi a) := by
    simpa only [pow_one] using (integrable_moments 1).integrableOn (s := Ioi a)
  have hD : IntegrableOn D (Ioi a) :=
    h0.sub ((integrable_moments 2).integrableOn) |>.neg |>.sub
      (hm1.const_mul (2*a))
  have hF (x : ℝ) : HasDerivAt F (D x) x := by
    have h := (((hasDerivAt_id x).mul (φ_deriv x)).neg).add ((φ_deriv x).const_mul (2*a))
    convert! h using 1
    simp only [D, id_eq]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [neg_zero, mul_zero, zero_add] using h2.neg.add (h1.const_mul (2*a))
  have htail : (∫ x in Ioi a, φ x) = tail a := by
    have hn : 0 ≤ ∫ x in Ioi a, gaussianPDFReal 0 1 x :=
      integral_nonneg (μ := volume.restrict (Ioi a)) (f := gaussianPDFReal 0 1)
        fun x => gaussianPDFReal_nonneg 0 1 x
    rw [tail, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal hn]
    rfl
  calc
    (∫ x in Ioi a, (x-a)^2 * φ x) = ∫ x in Ioi a, (D x + (1+a^2) * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [D]; ring
    _ = _ := by
      rw [integral_add hD (h0.const_mul _), integral_const_mul,
        integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hF x) hD hlim, htail]
      simp only [F]
      ring

private lemma continuous_clip (t : ℝ) : Continuous (fun x => clip x t) := by
  unfold clip
  fun_prop

private lemma clip_bounds (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |clip x t| ≤ t ∧ |clip x t| ≤ |x| ∧ |x - clip x t| ≤ |x| := by
  rcases le_total x (-t) with hx | hx
  · have h : clip x t = -t := by unfold clip; rw [min_eq_left (by linarith), max_eq_left hx]
    rw [h, abs_of_nonpos (by linarith : -t ≤ 0), abs_of_nonpos (by linarith : x ≤ 0),
      abs_of_nonpos (by linarith : x - -t ≤ 0)]
    constructor <;> [linarith; constructor <;> linarith]
  · rcases le_total x t with hx' | hx'
    · have h : clip x t = x := by unfold clip; rw [min_eq_left hx', max_eq_right hx]
      rw [h, sub_self, abs_zero]
      exact ⟨abs_le.mpr ⟨hx, hx'⟩, le_rfl, abs_nonneg _⟩
    · have h : clip x t = t := by unfold clip; rw [min_eq_right hx', max_eq_right (by linarith)]
      rw [h, abs_of_nonneg ht, abs_of_nonneg (ht.trans hx'), abs_of_nonneg (sub_nonneg.mpr hx')]
      constructor <;> [exact le_rfl; constructor <;> linarith]

private lemma memLp_clip {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}
    (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 ≤ t) : MemLp (fun x => clip (X x) t) 2 μ := by
  apply hX.mono ((continuous_clip t).measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using (clip_bounds (X x) ht).2.1

private lemma std_error_square (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, (x - clip x a)^2 ∂gaussianReal 0 1) = 2 * ((1 + a^2) * tail a - a * φ a) := by
  let μ := gaussianReal 0 1
  let f := (Ioi a).indicator (fun x => (x-a)^2)
  have hf : Measurable f := ((continuous_id.sub continuous_const).pow 2).measurable.indicator measurableSet_Ioi
  have hbase : MemLp id 2 μ := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have hint : Integrable f μ := by
    apply Integrable.indicator _ measurableSet_Ioi
    exact (hbase.sub (memLp_const a)).integrable_sq
  have hintegral : (∫ x, f x ∂μ) = (1+a^2) * tail a - a * φ a := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    change (∫ x, φ x * f x) = _
    rw [← gaussian_tail_square]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Ioi a
      · simp only [f, indicator_of_mem hx]; ring
      · simp only [f, indicator_of_notMem hx, mul_zero]
  have hsymm : Measure.map (fun x : ℝ => -x) μ = μ := by
    simp only [μ, gaussianReal_map_neg, neg_zero]
  have hf_eq : ∀ x : ℝ, (x-clip x a)^2 = f x + f (-x) := by
    intro x
    by_cases hx : x ∈ Ioi a
    · have hx' : a < x := hx
      have hn : -x ∉ Ioi a := by simp only [mem_Ioi, not_lt]; linarith
      simp only [f, indicator_of_mem hx, indicator_of_notMem hn, add_zero, clip,
        min_eq_right hx'.le, max_eq_right (by linarith : -a ≤ a)]
    · by_cases hn : -x ∈ Ioi a
      · have hn' : a < -x := hn
        have hxa : x ≤ -a := by linarith
        simp only [f, indicator_of_mem hn, indicator_of_notMem hx, zero_add, clip,
          min_eq_left (by linarith : x ≤ a), max_eq_left hxa]
        ring
      · have hlo : -a ≤ x := by simp only [mem_Ioi, not_lt] at hn; linarith
        have hhi : x ≤ a := le_of_not_gt hx
        simp only [f, indicator_of_notMem hx, indicator_of_notMem hn, add_zero, clip,
          min_eq_left hhi, max_eq_right hlo, sub_self, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∫ x, f x + f (-x) ∂μ := integral_congr_ae (ae_of_all _ hf_eq)
    _ = _ := by
      have hm : AEMeasurable (fun x : ℝ => -x) μ := measurable_neg.aemeasurable
      have hind : Integrable (fun x => f (-x)) μ :=
        (hsymm ▸ hint).comp_aemeasurable hm
      rw [integral_add hint hind, ← integral_map hm hf.aestronglyMeasurable, hsymm, hintegral]
      ring

private lemma gaussian_error_rms (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (∫ x, (x - clip x t)^2 ∂gaussianReal 0 v) = clippingRMS (Real.sqrt (v : ℝ)) t := by
  let s := Real.sqrt (v : ℝ)
  by_cases hv : v = 0
  · subst v
    simp [clippingRMS, gaussianReal_zero_var, clip, ht, show -t ≤ 0 by linarith]
  have hsv : s^2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hs : 0 < s := Real.sqrt_pos_of_pos (by exact_mod_cast pos_iff_ne_zero.mpr hv)
  have hmap : Measure.map (fun x : ℝ => s*x) (gaussianReal 0 1) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hsv
  have hint : AEStronglyMeasurable (fun x : ℝ => (x - clip x t)^2) (gaussianReal 0 v) :=
    ((continuous_id.sub (continuous_clip t)).pow 2).measurable.aestronglyMeasurable
  rw [← hmap] at hint ⊢
  rw [integral_map (by fun_prop) hint]
  have ht' : 0 ≤ t/s := div_nonneg ht hs.le
  have hst : s * (t/s) = t := by field_simp
  have heq (x : ℝ) : clip (s*x) t = s * clip x (t/s) := by
    unfold clip
    rw [mul_max_of_nonneg _ _ hs.le, mul_min_of_nonneg _ _ hs.le, mul_neg, hst]
  simp_rw [heq, ← mul_sub, mul_pow, integral_const_mul, std_error_square _ ht']
  rw [clippingRMS, if_neg hs.ne']
  congr 1
  unfold φ
  field_simp
  ring

private lemma gaussian_square (v : ℝ≥0) : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable),
    integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

private lemma square_integral_of_law {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ} {v : ℝ≥0}
    (hX : Measurable X) (hLaw : Measure.map X μ = gaussianReal 0 v) (f : ℝ → ℝ)
    (hf : Measurable f) :
    (∫ x, (f (X x)) ^ 2 ∂μ) = ∫ x, (f x) ^ 2 ∂gaussianReal 0 v := by
  rw [← hLaw, integral_map hX.aemeasurable (hf.pow_const 2).aestronglyMeasurable]

private lemma memLp_of_law {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X : α → ℝ} {v : ℝ≥0}
    (hX : Measurable X) (hLaw : Measure.map X μ = gaussianReal 0 v) : MemLp X 2 μ := by
  have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
  change MemLp id (2 : ℝ≥0∞) (gaussianReal 0 v) at h
  rw [← hLaw] at h
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).mp h

private lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |∫ x, X x * Y x ∂μ| ≤ Real.sqrt (∫ x, (X x)^2 ∂μ) * Real.sqrt (∫ x, (Y x)^2 ∂μ) := by
  calc
    _ ≤ ∫ x, ‖X x‖ * ‖Y x‖ ∂μ := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (f := fun x => X x * Y x) (μ := μ))
    _ ≤ _ := by
      have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
      have h := integral_mul_norm_le_Lp_mul_Lq h22
        (by simpa using hX) (by simpa using hY)
      simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

theorem OMA.solution : type_of% @OMA.S_mo_255436.main := by
  intro mu v1 v2 alpha t hprob ht h1 h2 hα
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let U (x : ℝ × ℝ) := clip (X x) t
  let V (x : ℝ × ℝ) := clip (Y x) t
  let s1 := Real.sqrt (v1 : ℝ)
  let s2 := Real.sqrt (v2 : ℝ)
  let c := ∫ x, U x * V x ∂mu
  change |c| ≤ t^2 ∧ |c-alpha| ≤ s2 * clippingRMS s1 t + s1 * clippingRMS s2 t
  have hX : MemLp X 2 mu := memLp_of_law measurable_fst h1
  have hY : MemLp Y 2 mu := memLp_of_law measurable_snd h2
  have hU : MemLp U 2 mu := memLp_clip hX ht
  have hV : MemLp V 2 mu := memLp_clip hY ht
  have hA : MemLp (fun x => U x - X x) 2 mu := hU.sub hX
  have hB : MemLp (fun x => V x - Y x) 2 mu := hV.sub hY
  have hXs : (∫ x, (X x)^2 ∂mu) = (v1 : ℝ) := by
    simpa [id] using (square_integral_of_law measurable_fst h1 id measurable_id).trans (gaussian_square v1)
  have hYs : (∫ x, (Y x)^2 ∂mu) = (v2 : ℝ) := by
    simpa [id] using (square_integral_of_law measurable_snd h2 id measurable_id).trans (gaussian_square v2)
  have hUs : Real.sqrt (∫ x, (U x)^2 ∂mu) ≤ s1 := by
    apply Real.sqrt_le_sqrt
    rw [← hXs]
    apply integral_mono hU.integrable_sq hX.integrable_sq
    intro x
    change (U x)^2 ≤ (X x)^2
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (U x)) (clip_bounds (X x) ht).2.1 2
  have hAr : Real.sqrt (∫ x, (U x-X x)^2 ∂mu) = clippingRMS s1 t := by
    simp_rw [show ∀ x : ℝ × ℝ, (U x-X x)^2 = (X x-U x)^2 from fun x => by ring]
    change Real.sqrt (∫ x, ((fun z => z - clip z t) (X x)) ^ 2 ∂mu) = _
    rw [square_integral_of_law (X := X) measurable_fst h1 (fun z => z - clip z t)
      (continuous_id.sub (continuous_clip t)).measurable]
    exact gaussian_error_rms v1 ht
  have hBr : Real.sqrt (∫ x, (V x-Y x)^2 ∂mu) = clippingRMS s2 t := by
    simp_rw [show ∀ x : ℝ × ℝ, (V x-Y x)^2 = (Y x-V x)^2 from fun x => by ring]
    change Real.sqrt (∫ x, ((fun z => z - clip z t) (Y x)) ^ 2 ∂mu) = _
    rw [square_integral_of_law (X := Y) measurable_snd h2 (fun z => z - clip z t)
      (continuous_id.sub (continuous_clip t)).measurable]
    exact gaussian_error_rms v2 ht
  constructor
  · have h := norm_integral_le_of_norm_le_const (μ := mu) (f := fun x => U x * V x)
        (C := t^2) (ae_of_all _ fun x => by
          simp only [Real.norm_eq_abs, abs_mul, pow_two]
          exact mul_le_mul ((clip_bounds (X x) ht).1) ((clip_bounds (Y x) ht).1) (abs_nonneg _) ht)
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  · have hsplit : c-alpha = (∫ x, (U x-X x) * Y x ∂mu) + (∫ x, U x * (V x-Y x) ∂mu) := by
      have ha : Integrable (fun x => (U x-X x) * Y x) mu := hA.integrable_mul hY
      have hb : Integrable (fun x => U x * (V x-Y x)) mu := hU.integrable_mul hB
      have hu : Integrable (fun x => U x * V x) mu := hU.integrable_mul hV
      have hx : Integrable (fun x => X x * Y x) mu := hX.integrable_mul hY
      change (∫ x, U x * V x ∂mu) - alpha = _
      change (∫ x, X x * Y x ∂mu) = alpha at hα
      rw [← integral_add ha hb, ← hα, ← integral_sub hu hx]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have ha := cs hA hY
    rw [hAr, hYs, mul_comm] at ha
    have hb := cs hU hB
    rw [hBr] at hb
    have hn : 0 ≤ clippingRMS s2 t := hBr ▸ Real.sqrt_nonneg _
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ha (hb.trans (mul_le_mul_of_nonneg_right hUs hn)))


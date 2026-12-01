import Mathlib

/-!
# A finite-sample lower bound for integer linear-fractional CDFs

For the two largest adjacent parameters of the bounded family, transform an
observation by the smaller model's own CDF.  That observation is uniform under
the first model; its density under the second is the square of `rootDensity`.
The explicit affinity tensorizes.  Splitting an arbitrary binary decision event
and integrating the elementary inequality 2ab ≤ a²+b² bounds its error.

Source: https://mathoverflow.net/questions/140228 (Eckhard, CC BY-SA 3.0).
-/

namespace IntegerCdfSampling

open MeasureTheory Set

noncomputable section

def rootDensity (a u : ℝ) := Real.sqrt (a*(a+1))/(a+u)
def affinity (a : ℝ) := Real.sqrt (a*(a+1))*(Real.log (a+1)-Real.log a)
def unitMass : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def sampleMass (s : ℕ) : Measure (Fin s → ℝ) := Measure.pi fun _ => unitMass
def sampleRoot (a : ℝ) {s : ℕ} (u : Fin s → ℝ) := ∏ i, rootDensity a (u i)

instance : IsProbabilityMeasure unitMass := by
  constructor
  simp [unitMass, Real.volume_Ioc]

instance (s : ℕ) : IsProbabilityMeasure (sampleMass s) := by
  unfold sampleMass
  infer_instance

theorem root_cont {a : ℝ} (ha : 0 < a) :
    ContinuousOn (rootDensity a) (Icc 0 1) := by
  unfold rootDensity
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro u hu
  linarith [hu.1]

theorem affinity_integral {a : ℝ} (ha : 0 < a) :
    (∫ u, rootDensity a u ∂unitMass) = affinity a := by
  let F := fun u : ℝ => Real.sqrt (a*(a+1))*Real.log (a+u)
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F (rootDensity a u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hn : 0 < a+u := by linarith [hu.1]
    convert! (((hasDerivAt_id u).const_add a).log hn.ne').const_mul
      (Real.sqrt (a*(a+1))) using 1
    simp [rootDensity,div_eq_mul_inv]
  have hc := root_cont ha
  rw [← uIcc_of_le zero_le_one] at hc
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one] at H
  rw [show (∫ u, rootDensity a u ∂unitMass) = _ from H]
  simp [F,affinity,mul_sub]

theorem density_mass {a : ℝ} (ha : 0 < a) :
    (∫ u, (rootDensity a u)^2 ∂unitMass) = 1 := by
  let F := fun u : ℝ => (a+1)*u/(a+u)
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F ((rootDensity a u)^2) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hn : 0 < a+u := by linarith [hu.1]
    convert! (((hasDerivAt_id u).const_mul (a+1)).div ((hasDerivAt_id u).const_add a) hn.ne') using 1
    simp [rootDensity, div_pow, Real.sq_sqrt (by positivity : 0 ≤ a*(a+1))]
    ring
  have hc := (root_cont ha).pow 2
  rw [← uIcc_of_le zero_le_one] at hc
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one] at H
  rw [show (∫ u, (rootDensity a u)^2 ∂unitMass) = _ from H]
  simp [F,ne_of_gt (show 0 < a+1 by positivity)]

theorem sample_affinity {a : ℝ} (ha : 0 < a) (s : ℕ) :
    (∫ u, sampleRoot a u ∂sampleMass s) = affinity a ^ s := by
  unfold sampleRoot sampleMass
  rw [integral_fintype_prod_eq_pow,affinity_integral ha,Fintype.card_fin]

theorem sample_density_mass {a : ℝ} (ha : 0 < a) (s : ℕ) :
    (∫ u, (sampleRoot a u)^2 ∂sampleMass s) = 1 := by
  unfold sampleRoot sampleMass
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_pow (ι := Fin s) (μ := unitMass)
    (fun t => (rootDensity a t)^2),density_mass ha,one_pow]

private theorem event_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {E : Set X} {c : ℝ} (h₁ : Integrable (fun _ : X => (1:ℝ)) μ)
    (hw : Integrable w μ) (h₂ : Integrable (fun x => w x ^ 2) μ) :
    2*c*(∫ x in E, w x ∂μ) ≤
        (∫ _ in E, (1:ℝ) ∂μ) + c^2*(∫ x in E, w x ^ 2 ∂μ) ∧
    2*c*(∫ x in E, w x ∂μ) ≤
        (∫ x in E, w x ^ 2 ∂μ) + c^2*(∫ _ in E, (1:ℝ) ∂μ) := by
  have hw' := hw.integrableOn (s := E)
  have h₁' := h₁.integrableOn (s := E)
  have h₂' := h₂.integrableOn (s := E)
  constructor
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁' (h₂'.const_mul _)]
    apply integral_mono ((hw'.const_mul _)) (h₁'.add (h₂'.const_mul _))
    intro x
    change 2*c*w x ≤ 1 + c^2*w x^2
    nlinarith only [sq_nonneg (1-c*w x)]
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₂' (h₁'.const_mul _)]
    apply integral_mono (hw'.const_mul _) (h₂'.add (h₁'.const_mul _))
    intro x
    change 2*c*w x ≤ w x^2 + c^2*1
    nlinarith only [sq_nonneg (w x-c)]

/-- Any measurable binary rule with both error probabilities at most δ must
respect this bound.  The density under the second model is w² relative to μ. -/
theorem testing_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {E : Set X} (hE : MeasurableSet E)
    (h₁ : Integrable (fun _ : X => (1:ℝ)) μ) (hw : Integrable w μ)
    (h₂ : Integrable (fun x => w x ^ 2) μ) (hw₀ : 0 ≤ ∫ x, w x ∂μ)
    (hn₁ : (∫ _ : X, (1:ℝ) ∂μ) = 1) (hn₂ : (∫ x, w x ^ 2 ∂μ) = 1)
    {δ : ℝ} (hδ : 0 < δ) (err₁ : (∫ _ in E, (1:ℝ) ∂μ) ≤ δ)
    (err₂ : (∫ x in Eᶜ, w x ^ 2 ∂μ) ≤ δ) :
    (∫ x, w x ∂μ)^2 ≤ 4*δ := by
  let c := Real.sqrt δ
  have hc : 0 < c := Real.sqrt_pos.mpr hδ
  have hcc : c^2 = δ := Real.sq_sqrt hδ.le
  have whole₁ := integral_add_compl hE h₁
  have whole₂ := integral_add_compl hE h₂
  have wholew := integral_add_compl hE hw
  rw [hn₁] at whole₁
  rw [hn₂] at whole₂
  have ep : 0 ≤ ∫ _ in E, (1:ℝ) ∂μ := integral_nonneg fun _ => zero_le_one
  have ec : 0 ≤ ∫ x in Eᶜ, w x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have ub₁ : (∫ _ in Eᶜ, (1:ℝ) ∂μ) ≤ 1 := by linarith
  have ub₂ : (∫ x in E, w x ^ 2 ∂μ) ≤ 1 := by linarith
  have left := (event_bound (E := E) (c := c) h₁ hw h₂).1
  have right := (event_bound (E := Eᶜ) (c := c) h₁ hw h₂).2
  rw [hcc] at left right
  have bound : (∫ x, w x ∂μ) ≤ 2*c := by
    apply (mul_le_mul_iff_right₀ hc).mp
    nlinarith only [left,right,err₁,err₂,hcc,
      mul_le_mul_of_nonneg_left ub₁ hδ.le, mul_le_mul_of_nonneg_left ub₂ hδ.le,
      congrArg (fun y : ℝ => 2*c*y) wholew]
  nlinarith only [hcc, mul_self_le_mul_self hw₀ bound]

theorem finite_sample_lower {a : ℝ} (ha : 0 < a) (s : ℕ)
    {E : Set (Fin s → ℝ)} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (err₁ : (∫ _ in E, (1:ℝ) ∂sampleMass s) ≤ δ)
    (err₂ : (∫ u in Eᶜ, (sampleRoot a u)^2 ∂sampleMass s) ≤ δ) :
    (affinity a ^ s)^2 ≤ 4*δ := by
  have hc := root_cont ha
  rw [← uIcc_of_le zero_le_one] at hc
  have hi : Integrable (rootDensity a) unitMass :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc.intervalIntegrable
  have hi₂ : Integrable (fun u => (rootDensity a u)^2) unitMass :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.pow 2).intervalIntegrable
  have hs : Integrable (sampleRoot a) (sampleMass s) :=
    Integrable.fintype_prod (fun _ : Fin s => hi)
  have hs₂ : Integrable (fun u => (sampleRoot a u)^2) (sampleMass s) := by
    unfold sampleRoot sampleMass
    simp_rw [← Finset.prod_pow]
    exact Integrable.fintype_prod (fun _ : Fin s => hi₂)
  have hpos : 0 ≤ (∫ u, sampleRoot a u ∂sampleMass s) := by
    rw [sample_affinity ha]
    apply pow_nonneg
    unfold affinity
    apply mul_nonneg (Real.sqrt_nonneg _)
    exact sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn ha
      (show 0 < a+1 by positivity) (by linarith))
  rw [← sample_affinity ha]
  exact testing_bound hE (integrable_const 1) hs hs₂ hpos (by simp)
    (sample_density_mass ha s) hδ err₁ err₂

open ProbabilityTheory in
/-- Two-sided count bound at a single evaluation site. For iid observations
use the indicator that the observation is at or below the site, with mean p. -/
theorem finite_sample_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ} (hs : 0 < s) {X : Fin s → Ω → ℝ}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, AEMeasurable (X i) μ)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1) {p : ℝ}
    (hMean : ∀ i, (∫ ω, X i ω ∂μ) = p) {d : ℝ} (hd : 0 ≤ d) :
    μ.real {ω | d/2 ≤ |(∑ i, X i ω)/(s:ℝ) - p|} ≤ 2*Real.exp (-(s:ℝ)*d^2/2) := by
  let W := fun ω => ∑ i, (X i ω-p)
  have hCentered : iIndepFun (fun i ω => X i ω-p) μ :=
    hInd.comp (fun _ x => x-p) (fun _ => measurable_id.sub_const _)
  have hsub (i : Fin s) :
      HasSubgaussianMGF (fun ω => X i ω-p) (1/4 : NNReal) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (hMeas i) (hBound i)
    rw [hMean i] at h
    convert! h using 1
    norm_num
  have htotal : HasSubgaussianMGF W (∑ _ : Fin s, (1/4 : NNReal)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hCentered (fun i _ => hsub i)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have ht : 0 ≤ (s:ℝ)*d/2 := by positivity
  have ge := htotal.measure_ge_le ht
  have le := htotal.neg.measure_ge_le ht
  have event : {ω | d/2 ≤ |(∑ i, X i ω)/(s:ℝ) - p|} =
      {ω | (s:ℝ)*d/2 ≤ W ω} ∪ {ω | (s:ℝ)*d/2 ≤ (-W) ω} := by
    ext ω
    change (d/2 ≤ |(∑ i, X i ω)/(s:ℝ) - p|) ↔
      (s:ℝ)*d/2 ≤ W ω ∨ (s:ℝ)*d/2 ≤ -(W ω)
    have eq : W ω = (s:ℝ)*((∑ i, X i ω)/(s:ℝ)-p) := by
      simp only [W,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [eq,le_abs']
    constructor
    · rintro (h|h)
      · right; nlinarith only [mul_nonneg hs'.le (sub_nonneg.mpr h)]
      · left; nlinarith only [mul_nonneg hs'.le (sub_nonneg.mpr h)]
    · rintro (h|h)
      · right; by_contra! bad; nlinarith only [mul_pos hs' (sub_pos.mpr bad),h]
      · left; by_contra! bad; nlinarith only [mul_pos hs' (sub_pos.mpr bad),h]
  rw [event]
  apply (measureReal_union_le _ _).trans
  have csum : (↑(∑ _ : Fin s, (1/4:NNReal)) : ℝ) = (s:ℝ)/4 := by simp; ring
  rw [csum] at ge le
  have hexp : -((s:ℝ)*d/2)^2 / (2*((s:ℝ)/4)) =
      -(s:ℝ)*d^2/2 := by
    field_simp
    ring
  rw [hexp] at ge le
  linarith only [ge,le]

end
end IntegerCdfSampling

#print axioms IntegerCdfSampling.sample_affinity
#print axioms IntegerCdfSampling.testing_bound
#print axioms IntegerCdfSampling.finite_sample_lower
#print axioms IntegerCdfSampling.finite_sample_upper

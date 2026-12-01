import Mathlib

/-!
# Time derivative of the squared spatial L² norm

Source: Isaac, https://mathoverflow.net/questions/458330 (CC BY-SA 4.0).
Formalization: @thomasharvey94. Nikita Evseev previously discussed the question
at https://mathoverflow.net/a/458890. The proof below uses a supporting affine
functional at a typical time and the given absolute continuity of the energy.

The Sobolev curve is expressed through its Bochner integral representative.
The statement allows every finite spatial measure, including arclength on the
circle. The time conditions suffice locally, with no time-exponent pairing.
-/

section
namespace EnergyChain
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem support_inequality {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    2*(∫ x, u x*v x ∂μ) - (∫ x, (u x)^2 ∂μ) ≤ ∫ x, (v x)^2 ∂μ := by
  have hsqU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hsqV := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have prod : Integrable (fun x => u x*v x) μ := hu.integrable_mul hv
  have hpt (x : α) : 2*(u x*v x) - (u x)^2 ≤ (v x)^2 := by nlinarith [sq_nonneg (v x-u x)]
  have hi := integral_mono ((prod.const_mul 2).sub hsqU) hsqV hpt
  simp only [Pi.sub_apply] at hi
  rwa [integral_sub (prod.const_mul 2) hsqU, integral_const_mul] at hi

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (p r : ℝ≥0∞)
variable [Fact (1 ≤ p)] [Fact (1 ≤ r)] [ENNReal.HolderConjugate p r]

noncomputable def pairing (v : Lp ℝ p μ) : Lp ℝ r μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p r v

theorem pairing_toLp {v : α → ℝ} (hv : MemLp v p μ) (u : Lp ℝ r μ) :
    pairing μ p r (hv.toLp v) u = ∫ x, v x*u x ∂μ := by
  rw [pairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  simp [hx]

end EnergyChain
end

section
namespace EnergyChain
open MeasureTheory Set Filter
open scoped Topology

/-- An almost-everywhere supporting affine functional gives the derivative
at a contact point, even when the curve has exceptional spatial slices. -/
theorem tangent_derivative {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a b t : ℝ} (ht : t ∈ Ioo a b) {E : ℝ → ℝ} {F : ℝ → B} {v : B}
    (L : B →L[ℝ] ℝ) (hE : ContinuousOn E (Ioo a b)) (hF : ContinuousOn F (Ioo a b))
    (hdE : DifferentiableAt ℝ E t) (hdF : HasDerivAt F v t)
    (hs : ∀ᵐ s ∂volume.restrict (Ioo a b), E t - L (F t) ≤ E s - L (F s)) :
    HasDerivAt E (L v) t := by
  let H (s : ℝ) := E s - L (F s)
  have hc : ContinuousOn H (Ioo a b) := hE.sub (L.continuous.comp_continuousOn hF)
  have he : (fun s => max (H t) (H s)) =ᵐ[volume.restrict (Ioo a b)] H := by
    filter_upwards [hs] with s h using max_eq_right h
  have eq := Measure.eqOn_Ioo_of_ae_eq volume he (continuousOn_const.sup hc) hc
  have hmin : IsMinOn H (Ioo a b) t := fun s hs => (max_eq_right_iff.mp (eq hs))
  have hdL : HasDerivAt (fun s => L (F s)) (L v) t := L.hasFDerivAt.comp_hasDerivAt t hdF
  have hd := (hmin.isLocalMin (isOpen_Ioo.mem_nhds ht)).hasDerivAt_eq_zero (hdE.hasDerivAt.sub hdL)
  simpa only [sub_eq_zero.mp hd] using hdE.hasDerivAt

end EnergyChain
end

section
namespace EnergyChain
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The integral representative of a Bochner Sobolev curve on a finite time
interval. Both the spatial Lᵖ bound and the identity for the scalar energy
are assumed only at almost every time. -/
theorem source_rule {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p r : ℝ≥0∞) [Fact (1≤p)] [Fact (1≤r)] [ENNReal.HolderConjugate p r] (hp : 2≤p)
    {a b : ℝ} (hab : a < b) (F V : ℝ → Lp ℝ r μ) (E : ℝ → ℝ)
    (hV : IntervalIntegrable V volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, V s)
    (hE : AbsolutelyContinuousOnInterval E a b)
    (hs : ∀ᵐ t ∂volume.restrict (Ioo a b), MemLp (fun x => F t x) p μ ∧
        E t = ∫ x, (F t x)^2 ∂μ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt E (2*∫ x, F t x*V t x ∂μ) t := by
  have heq : EqOn F (fun t => F a + ∫ s in a..t, V s) (Ioo a b) :=
    fun t ht => hF t ⟨ht.1.le,ht.2.le⟩
  have hsub : Ioo a b ⊆ uIcc a b := fun t ht => by
    rw [uIcc_of_le hab.le];exact ⟨ht.1.le,ht.2.le⟩
  have ha : a∈uIcc a b := left_mem_uIcc
  have hFc : ContinuousOn F (Ioo a b) := (continuousOn_const.add
    ((intervalIntegral.continuousOn_primitive_interval' hV ha).mono hsub)).congr heq
  rw [ae_restrict_iff' measurableSet_Ioo] at hs ⊢
  filter_upwards [hV.ae_hasDerivAt_integral,hE.ae_differentiableAt,hs] with t hdv hdE hs₀
  intro ht
  obtain ⟨hm,he⟩ := hs₀ ht
  let L := pairing μ p r (hm.toLp (fun x => F t x))
  have hpair (u : Lp ℝ r μ) : L u = ∫ x, F t x*u x ∂μ := pairing_toLp μ p r hm u
  have hF' : HasDerivAt F (V t) t := by
    apply ((hdv (hsub ht) a ha).const_add (F a)).congr_of_eventuallyEq
    exact heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
  have hsup : ∀ᵐ s ∂volume.restrict (Ioo a b),
      E t - ((2:ℝ) • L) (F t) ≤ E s - ((2:ℝ) • L) (F s) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hs] with s hs₁
    intro hs₂
    obtain ⟨hm',he'⟩ := hs₁ hs₂
    simp only [smul_apply, smul_eq_mul,hpair,he,he']
    have hsq := support_inequality (hm.mono_exponent hp) (hm'.mono_exponent hp)
    simp_rw [←sq] 
    linarith
  have H := tangent_derivative ht ((2:ℝ) • L) (hE.continuousOn.mono hsub) hFc
    (hdE (hsub ht)) hF' hsup
  simpa only [smul_apply,smul_eq_mul,hpair] using H


/-- Localizing along the positive integers gives the half-line used in the
question, with no relation required between the two time exponents. -/
theorem halfline_rule {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p r : ℝ≥0∞) [Fact (1≤p)] [Fact (1≤r)] [ENNReal.HolderConjugate p r] (hp : 2≤p)
    (F V : ℝ → Lp ℝ r μ) (E : ℝ → ℝ)
    (hV : ∀ T : ℝ, 0<T → IntervalIntegrable V volume 0 T)
    (hF : ∀ t : ℝ, 0≤t → F t = F 0 + ∫ s in 0..t, V s)
    (hE : ∀ T : ℝ, 0<T → AbsolutelyContinuousOnInterval E 0 T)
    (hs : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), MemLp (fun x => F t x) p μ ∧
        E t = ∫ x, (F t x)^2 ∂μ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), HasDerivAt E (2*∫ x, F t x*V t x ∂μ) t := by
  have H (n : ℕ) : ∀ᵐ t ∂volume, t∈Ioo (0:ℝ) (n+1) → HasDerivAt E (2*∫ x, F t x*V t x ∂μ) t := by
    have hT : (0:ℝ)<n+1 := by positivity
    rw [←ae_restrict_iff' measurableSet_Ioo]
    exact source_rule μ p r hp hT F V E (hV _ hT) (fun t ht => hF t ht.1) (hE _ hT)
      (ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) hs)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr H] with t ht
  intro ht₀
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨ht₀,by linarith⟩

end EnergyChain
end

#print axioms EnergyChain.halfline_rule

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

/-- Fermat's rule at a point of differentiability requires only an essential
minimum on an interval containing the point. -/
theorem zero_of_essential_min {a b t d : ℝ} {H : ℝ → ℝ} (ht : t∈Ioo a b)
    (hd : HasDerivAt H d t)
    (hs : ∀ᵐ s ∂volume.restrict (Ioo a b), H t ≤ H s) : d=0 := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hs
  have dense := Measure.dense_of_ae hs
  have hgood {l r : ℝ} (hlr : l<r) (hl : a≤l) (hr : r≤b) :
      ∃ s∈Ioo l r, H t ≤ H s := by
    obtain ⟨s,hsg,hsm⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hlr)
    exact ⟨s,hsm,hsg ⟨hl.trans_lt hsm.1,hsm.2.trans_le hr⟩⟩
  obtain ⟨hleft,hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  rcases lt_trichotomy d 0 with hneg|heq|hpos
  · have hnear : ∀ᶠ s in 𝓝[>] t, slope H t s < 0 := hright.eventually (gt_mem_nhds hneg)
    obtain ⟨r,hr,hP⟩ := (nhdsGT_basis t).mem_iff.mp hnear
    obtain ⟨s,hs',hH⟩ := hgood (lt_min hr ht.2) ht.1.le (min_le_right r b)
    have hn := hP (show s∈Ioo t r from ⟨hs'.1,hs'.2.trans_le (min_le_left _ _)⟩)
    change slope H t s < 0 at hn
    rw [slope_def_field] at hn
    exact False.elim ((not_lt_of_ge (div_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hs'.1.le))) hn)
  · exact heq
  · have hnear : ∀ᶠ s in 𝓝[<] t, 0 < slope H t s := hleft.eventually (lt_mem_nhds hpos)
    obtain ⟨l,hl,hP⟩ := (nhdsLT_basis t).mem_iff.mp hnear
    obtain ⟨s,hs',hH⟩ := hgood (max_lt hl ht.1) (le_max_right l a) ht.2.le
    have hp := hP (show s∈Ioo l t from ⟨(le_max_left _ _).trans_lt hs'.1,hs'.2⟩)
    change 0 < slope H t s at hp
    rw [slope_def_field] at hp
    exact False.elim ((not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hH)
      (sub_nonpos.mpr hs'.2.le))) hp)

end EnergyChain
end
section

namespace EnergyChain
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- All common differentiability times satisfy the identity if the scalar
energy agrees with the spatial norm at that time and almost everywhere.
The scalar representative can be arbitrary away from these times. -/
theorem derivative_at_good_time {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p r : ℝ≥0∞)
    [Fact (1≤p)] [Fact (1≤r)] [ENNReal.HolderConjugate p r] (hp : 2≤p)
    {a b t : ℝ} (ht : t∈Ioo a b) (F : ℝ → Lp ℝ r μ) (V : Lp ℝ r μ) (E : ℝ → ℝ)
    (hF : HasDerivAt F V t) (hE : DifferentiableAt ℝ E t)
    (hm : MemLp (fun x => F t x) p μ) (he : E t = ∫ x, (F t x)^2 ∂μ)
    (hs : ∀ᵐ s ∂volume.restrict (Ioo a b), MemLp (fun x => F s x) p μ ∧
        E s = ∫ x, (F s x)^2 ∂μ) :
    HasDerivAt E (2*∫ x, F t x*V x ∂μ) t := by
  let L := pairing μ p r (hm.toLp (fun x => F t x))
  have hpair (u : Lp ℝ r μ) : L u = ∫ x, F t x*u x ∂μ := pairing_toLp μ p r hm u
  let H (s : ℝ) := E s - 2*L (F s)
  have hsup : ∀ᵐ s ∂volume.restrict (Ioo a b), H t≤H s := by
    filter_upwards [hs] with s hs'
    obtain ⟨hm',he'⟩ := hs'
    simp only [H,hpair,he,he']
    have H₀ := support_inequality (hm.mono_exponent hp) (hm'.mono_exponent hp)
    simp_rw [←sq]
    linarith
  have hdL : HasDerivAt (fun s => L (F s)) (L V) t := L.hasFDerivAt.comp_hasDerivAt t hF
  have hdH : HasDerivAt H (deriv E t - 2*L V) t := hE.hasDerivAt.sub (hdL.const_mul 2)
  have eq := sub_eq_zero.mp (zero_of_essential_min ht hdH hsup)
  simpa only [eq,hpair] using hE.hasDerivAt

end EnergyChain
end
#print axioms EnergyChain.derivative_at_good_time

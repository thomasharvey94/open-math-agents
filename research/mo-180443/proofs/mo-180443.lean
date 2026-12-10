import OMAStatements.S_mo_180443

namespace DelayedFiltering
open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_180443
open scoped Matrix
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H F J : MeasurableSpace Ω}

private lemma mixed_zero {e z : Ω → ℝ} (hHF : H ≤ F) (hF : F ≤ m) (hJ : J ≤ m)
    (hind : Indep J F μ) (he : StronglyMeasurable[F] e)
    (hz : StronglyMeasurable[J] z) (he2 : MemLp e 2 μ) (hz2 : MemLp z 2 μ)
    (hc : (∫ ω, z ω ∂μ) = 0) : μ[e*z | H] =ᵐ[μ] 0 := by
  have hzero : μ[z | F] =ᵐ[μ] 0 := by
    change _ =ᵐ[μ] (fun _ => (0 : ℝ))
    simpa only [hc] using condExp_indep_eq hJ hF hz hind
  have hmix : μ[e*z | F] =ᵐ[μ] 0 := by
    have hp : Integrable (e*z) μ := memLp_one_iff_integrable.mp (hz2.mul he2)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left he hp (hz2.integrable one_le_two),
      hzero] with ω h1 h2
    simpa [Pi.mul_apply, h2] using h1
  exact (condExp_condExp_of_le hHF hF).symm.trans
    ((condExp_congr_ae hmix).trans (by simp))

private lemma predict_cov {e f z v : Ω → ℝ} (hHF : H ≤ F) (hF : F ≤ m) (hJ : J ≤ m)
    (hind : Indep J F μ) (he : StronglyMeasurable[F] e) (hf : StronglyMeasurable[F] f)
    (hz : StronglyMeasurable[J] z) (hv : StronglyMeasurable[J] v)
    (he2 : MemLp e 2 μ) (hf2 : MemLp f 2 μ) (hz2 : MemLp z 2 μ) (hv2 : MemLp v 2 μ)
    (hcz : (∫ ω, z ω ∂μ) = 0) (hcv : (∫ ω, v ω ∂μ) = 0) :
    μ[(e+z)*(f+v) | H] =ᵐ[μ] fun ω => μ[e*f | H] ω + ∫ a, z a*v a ∂μ := by
  have hef : Integrable (e*f) μ := memLp_one_iff_integrable.mp (hf2.mul he2)
  have hev : Integrable (e*v) μ := memLp_one_iff_integrable.mp (hv2.mul he2)
  have hfz : Integrable (f*z) μ := memLp_one_iff_integrable.mp (hz2.mul hf2)
  have hzv : Integrable (z*v) μ := memLp_one_iff_integrable.mp (hv2.mul hz2)
  rw [show (e+z)*(f+v) = e*f + e*v + f*z + z*v by ring]
  filter_upwards [condExp_add ((hef.add hev).add hfz) hzv H, condExp_add (hef.add hev) hfz H,
    condExp_add hef hev H, mixed_zero (m := m) (μ := μ) hHF hF hJ hind he hv he2 hv2 hcv,
    mixed_zero (m := m) (μ := μ) hHF hF hJ hind hf hz hf2 hz2 hcz,
    condExp_indep_eq hJ (hHF.trans hF) (hz.mul hv) (indep_of_indep_of_le_right hind hHF)]
    with ω h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply] at h1 h2 h3
  simp only [Pi.zero_apply] at h4 h5
  rw [h1,h2,h3,h4,h5,h6]
  simp

private lemma predict_mean {s z s' : Ω → ℝ} (a : ℝ) (hH : H ≤ m) (hJ : J ≤ m)
    (hind : Indep J H μ) (hz : StronglyMeasurable[J] z)
    (hs2 : MemLp s 2 μ) (hz2 : MemLp z 2 μ) (hc : (∫ ω, z ω ∂μ) = 0)
    (hrec : s' =ᵐ[μ] s + (fun _ => a) + z) :
    μ[s' | H] =ᵐ[μ] μ[s | H] + (fun _ => a) := by
  have hzero : μ[z | H] =ᵐ[μ] 0 := by
    change _ =ᵐ[μ] (fun _ => (0 : ℝ))
    simpa only [hc] using condExp_indep_eq hJ hH hz hind
  have hs := hs2.integrable one_le_two
  have ha : Integrable (fun _ : Ω => a) μ := integrable_const _
  filter_upwards [condExp_congr_ae hrec, condExp_add (hs.add ha) (hz2.integrable one_le_two) H,
    condExp_add hs ha H, hzero] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at *
  rw [h1,h2,h3,h4,condExp_const hH]
  simp

end DelayedFiltering

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_180443 DelayedFiltering
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_180443.main := by
  intro Ω m μ inst d p t y A b x w F J hF hJ hobs hind hx hw hx2 hw2 hcenter hstep
  let H := MeasurableSpace.comap y inferInstance
  have obs (k) : H ≤ F k := hobs k
  have hprobe (k) (q : Vec d) : probe (x (k+1)) q =ᵐ[μ]
      probe (x k) (q ᵥ* A) + (fun _ => q ⬝ᵥ b k) + probe (w k) q := by
    filter_upwards [hstep k] with ω hh
    simp [probe, hh, dotProduct_add, Matrix.dotProduct_mulVec]
  have update (k) (q : Vec d) : μ[probe (x (k+1)) q | H] =ᵐ[μ]
      μ[probe (x k) (q ᵥ* A) | H] + (fun _ => q ⬝ᵥ b k) :=
    predict_mean (m := m) (μ := μ) _ ((obs k).trans (hF k)) (hJ k) (indep_of_indep_of_le_right (hind k) (obs k))
      (hw k q) (hx2 k _) (hw2 k q) (hcenter k q) (hprobe k q)
  let e := fun k q => @residual Ω m μ H (probe (x k) q)
  have err (k) (q : Vec d) : e (k+1) q =ᵐ[μ] e k (q ᵥ* A) + probe (w k) q := by
    filter_upwards [hprobe k q,update k q] with ω h1 h2
    simp only [Pi.add_apply] at *
    simp only [e,OMA.S_mo_180443.residual,Pi.sub_apply,h1,h2]
    ring
  have em (k) (q : Vec d) : StronglyMeasurable[F k] (e k q) :=
    (hx k q).sub (stronglyMeasurable_condExp.mono (obs k))
  have el (k) (q : Vec d) : MemLp (e k q) 2 μ :=
    (hx2 k q).sub ((hx2 k q).condExp one_le_two)
  dsimp only
  intro N
  induction N with
  | zero =>
    intro q r
    exact ⟨.rfl,.rfl⟩
  | succ k ih =>
    intro q r
    obtain ⟨hm,hp⟩ := ih (q ᵥ* A) (r ᵥ* A)
    constructor
    · exact (update k q).trans (hm.add (.rfl : (fun _ : Ω => q ⬝ᵥ b k) =ᵐ[μ] _))
    · have he := condExp_congr_ae (m := H) ((err k q).mul (err k r))
      have hv := predict_cov (m := m) (μ := μ) (obs k) (hF k) (hJ k) (hind k)
        (em k (q ᵥ* A)) (em k (r ᵥ* A)) (hw k q) (hw k r)
        (el k (q ᵥ* A)) (el k (r ᵥ* A)) (hw2 k q) (hw2 k r) (hcenter k q) (hcenter k r)
      exact he.trans (hv.trans (hp.add (.rfl : (fun _ : Ω =>
        ∫ ω, probe (w k) q ω * probe (w k) r ω ∂μ) =ᵐ[μ] _)))

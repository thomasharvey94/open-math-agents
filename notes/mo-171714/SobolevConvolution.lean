import Mathlib

/-!
# Convolution of two distributions of arbitrary Sobolev orders

Source: Zorgoth, https://mathoverflow.net/questions/171714 (CC BY-SA 3.0).
Willie Wong's comment identifies the weighted Fourier-L¹ endpoint.
Christian Remling points out the obstruction to a global Sobolev bound.
The weighted product estimate is a special case of Martin Friesen,
Regular Occupation Measures of Volterra Processes (2026), equation (2.1).
The convolution is characterized by its weighted Fourier density. The result
includes agreement on Schwartz functions, regularity after every Schwartz
cutoff, decay at infinity at nonnegative total order, and a single pair
lying in every Sobolev space whose convolution lies in none globally.
Formalization: @thomasharvey94.
-/

section

namespace SobolevConvolution
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ENNReal

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def wt (s:ℝ) (x:E) : ℂ := ((1+‖x‖^2)^(s/2):ℝ)
theorem wt_growth (s:ℝ) : (wt (E:=E) s).HasTemperateGrowth := by unfold wt;fun_prop
theorem wt_add (s t:ℝ) (x:E) : wt (s+t) x=wt s x*wt t x := by
  unfold wt
  norm_cast
  rw [←Real.rpow_add (by positivity)]
  congr 1
  ring

noncomputable def weightedFourier (s:ℝ) (u:𝓢'(E,ℂ)) := smulLeftCLM ℂ (wt s) (𝓕 u)
theorem weighted_eq (s:ℝ) (u:𝓢'(E,ℂ)) :
    weightedFourier s u = 𝓕 (besselPotential E ℂ s u) := by
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
  rfl

theorem weighted_injective (s:ℝ) : Function.Injective (weightedFourier (E:=E) s) := by
  intro f g h
  rw [weighted_eq,weighted_eq] at h
  have hh:=congrArg (fun x:𝓢'(E,ℂ)=>besselPotential E ℂ (-s) (𝓕⁻ x)) h
  simp only [fourierInv_fourier_eq] at hh
  simpa only [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero, ContinuousLinearMap.id_apply] using hh

noncomputable def prod (u v:Lp ℂ 2 (volume:Measure E)) : Lp ℂ 1 (volume:Measure E) :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 1 u v
theorem prod_ae (u v:Lp ℂ 2 (volume:Measure E)) :
    ⇑(prod u v)=ᵐ[volume] fun x=>u x*v x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder u v
theorem prod_norm (u v:Lp ℂ 2 (volume:Measure E)) : ‖prod u v‖ ≤ ‖u‖*‖v‖ := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r:=1) u v
  simpa [prod] using h

def HasProduct (s t:ℝ) (f g h:𝓢'(E,ℂ)) : Prop :=
  ∃ u v:Lp ℂ 2 (volume:Measure E),weightedFourier s f=u ∧ weightedFourier t g=v ∧
    weightedFourier (s+t) h=(prod u v : 𝓢'(E,ℂ))

theorem lp_injective {p:ℝ≥0∞} [Fact (1 ≤ p)] {u v:Lp ℂ p (volume:Measure E)}
    (h:(u:𝓢'(E,ℂ))=v) : u=v := by
  exact (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot) h

theorem product_unique {s t:ℝ} {f g:𝓢'(E,ℂ)} (hf:MemSobolev s 2 f) (hg:MemSobolev t 2 g) :
    ∃! h:𝓢'(E,ℂ),HasProduct s t f g h := by
  obtain ⟨u,hu⟩:=memSobolev_iff_exists_smulLeftCLM_fourier.mp hf
  obtain ⟨v,hv⟩:=memSobolev_iff_exists_smulLeftCLM_fourier.mp hg
  let h:=besselPotential E ℂ (-(s+t)) (𝓕⁻ (prod u v:𝓢'(E,ℂ)))
  have hh : weightedFourier (s+t) h=(prod u v:𝓢'(E,ℂ)) := by simp [weighted_eq,h]
  refine ⟨h,⟨u,v,hu,hv,hh⟩,?_⟩
  rintro h' ⟨u',v',hu',hv',hh'⟩
  have hu0 : weightedFourier s f=u := hu
  have hv0 : weightedFourier t g=v := hv
  obtain rfl:=lp_injective (hu0.symm.trans hu')
  obtain rfl:=lp_injective (hv0.symm.trans hv')
  exact weighted_injective _ (hh'.trans hh.symm)

theorem product_bound {s t:ℝ} {f g h:𝓢'(E,ℂ)} (hh:HasProduct s t f g h) :
    ∃ (u v:Lp ℂ 2 (volume:Measure E)) (w:Lp ℂ 1 (volume:Measure E)),
      weightedFourier s f=u ∧ weightedFourier t g=v ∧ weightedFourier (s+t) h=w ∧
      (⇑w=ᵐ[volume] fun x=>u x*v x) ∧ ‖w‖ ≤ ‖u‖*‖v‖ := by
  obtain ⟨u,v,hu,hv,hw⟩:=hh
  exact ⟨u,v,prod u v,hu,hv,hw,prod_ae u v,prod_norm u v⟩

end SobolevConvolution


end

section

namespace SobolevConvolution
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem embed_ae {p q:ℝ≥0∞} [hp:Fact (1 ≤ p)] [hq:Fact (1 ≤ q)]
    {u:Lp ℂ p (volume:Measure E)} {v:Lp ℂ q (volume:Measure E)} (h:(u:𝓢'(E,ℂ))=v) :
    ⇑u=ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable hp.out) ((Lp.memLp v).locallyIntegrable hq.out)
  intro g hdiff hcp
  have h1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcp.comp_left rfl
  have h2 : ContDiff ℝ ↑(⊤:ℕ∞) (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hdiff
  have hh:=congrArg (fun w:𝓢'(E,ℂ)=>w (h1.toSchwartzMap h2)) h
  simpa using hh

theorem mult_embed {p q:ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (s:ℝ)
    {u:Lp ℂ p (volume:Measure E)} {v:Lp ℂ q (volume:Measure E)}
    (h:⇑v=ᵐ[volume] fun x=>wt s x*u x) : smulLeftCLM ℂ (wt s) (u:𝓢'(E,ℂ))=v := by
  ext φ
  simp only [smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [SchwartzMap.smulLeftCLM_apply (wt_growth _),hx,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc]

theorem weighted_schwartz (s:ℝ) (f:𝓢(E,ℂ)) :
    weightedFourier s (f:𝓢'(E,ℂ))=(SchwartzMap.smulLeftCLM ℂ (wt s) (𝓕 f) : 𝓢'(E,ℂ)) := by
  unfold weightedFourier
  change smulLeftCLM ℂ (wt s) (𝓕 (SchwartzMap.toTemperedDistributionCLM E ℂ volume f))=_
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
  ext φ
  simp only [smulLeftCLM_apply_apply,SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.coe_apply]
  apply integral_congr_ae
  filter_upwards with x
  simp [SchwartzMap.smulLeftCLM_apply (wt_growth _),smul_eq_mul,mul_left_comm,mul_comm,mul_assoc]

theorem agrees_schwartz (s t:ℝ) (f g:𝓢(E,ℂ)) :
    HasProduct s t (f:𝓢'(E,ℂ)) (g:𝓢'(E,ℂ))
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g:𝓢'(E,ℂ)) := by
  let F:=SchwartzMap.smulLeftCLM ℂ (wt s) (𝓕 f)
  let G:=SchwartzMap.smulLeftCLM ℂ (wt t) (𝓕 g)
  let u:Lp ℂ 2 (volume:Measure E):=F.toLp 2 volume
  let v:Lp ℂ 2 (volume:Measure E):=G.toLp 2 volume
  refine ⟨u,v,?_,?_,?_⟩
  · rw [weighted_schwartz]
    exact (Lp.toTemperedDistribution_toLp_eq F).symm
  · rw [weighted_schwartz]
    exact (Lp.toTemperedDistribution_toLp_eq G).symm
  · rw [weighted_schwartz,SchwartzMap.fourier_convolution]
    ext φ
    simp only [SchwartzMap.coe_apply,Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [prod_ae u v,F.coeFn_toLp 2 volume,G.coeFn_toLp 2 volume] with x hp hF hG
    rw [hp]
    change u x=F x at hF
    change v x=G x at hG
    rw [hF,hG]
    simp [F,G,SchwartzMap.smulLeftCLM_apply (wt_growth _),wt_add,smul_eq_mul]
    ring_nf <;> simp

theorem wt_inverse (s:ℝ) (u:𝓢'(E,ℂ)) :
    smulLeftCLM ℂ (wt (-s)) (smulLeftCLM ℂ (wt s) u)=u := by
  rw [smulLeftCLM_smulLeftCLM_apply (wt_growth s) (wt_growth (-s))]
  have he:wt (E:=E) s*wt (-s)=fun _=>1 := by
    ext x
    rw [Pi.mul_apply,←wt_add,add_neg_cancel]
    simp [wt]
  rw [he,smulLeftCLM_const,one_smul]

theorem fourier_repr_nonneg {s t:ℝ} {f g h:𝓢'(E,ℂ)} (hst:0 ≤ s+t) (hh:HasProduct s t f g h) :
    ∃ w:Lp ℂ 1 (volume:Measure E), 𝓕 h=(w:𝓢'(E,ℂ)) := by
  obtain ⟨u,v,-,-,hp⟩:=hh
  have hb (x:E): ‖wt (-(s+t)) x‖ ≤ 1 := by
    rw [wt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
  have htop : MemLp (wt (E:=E) (-(s+t))) ∞ volume := memLp_top_of_bound
    (wt_growth _).1.continuous.aestronglyMeasurable 1 (ae_of_all _ hb)
  refine ⟨(htop.toLp _) • prod u v,?_⟩
  rw [Lp.toTemperedDistribution_smul_eq (wt_growth _) htop]
  rw [←hp]
  exact (wt_inverse _ _).symm

end SobolevConvolution


end

section

namespace SobolevConvolution
open MeasureTheory FourierTransform TemperedDistribution Set
open scoped SchwartzMap ENNReal

noncomputable def packet (a:ℝ) : ℝ → ℂ :=
  (Ioo 0 1).indicator fun x => (x^a : ℝ)

theorem packet_meas (a:ℝ) : Measurable (packet a) := by
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

theorem packet_two (a:ℝ) : MemLp (packet a) 2 volume ↔ -1 < 2*a := by
  rw [memLp_two_iff_integrable_sq_norm (packet_meas a).aestronglyMeasurable]
  have he : (fun x=>‖packet a x‖^2) = (Ioo 0 1).indicator (fun x:ℝ=>x^(2*a)) := by
    funext x
    by_cases hx:x∈Ioo (0:ℝ) 1
    · simp only [packet, indicator_of_mem hx,Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      rw [mul_comm (2:ℝ) a,Real.rpow_mul hx.1.le,Real.rpow_two]
    · simp [packet,hx]
  rw [he,integrable_indicator_iff measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]

theorem packet_mul (a b x:ℝ) : packet a x*packet b x=packet (a+b) x := by
  by_cases hx:x∈Ioo (0:ℝ) 1
  · simp [packet,hx,Real.rpow_add hx.1]
  · simp [packet,hx]

theorem wt_cancel (s:ℝ) (x:ℝ) : wt (-s) x*wt s x=1 := by
  rw [←wt_add,neg_add_cancel]
  simp [wt]

theorem supported_weight {p:ℝ≥0∞} {f:ℝ→ℂ} (s:ℝ) (hf:MemLp f p volume)
    (hs:∀ x∉Icc (0:ℝ) 1,f x=0) : MemLp (fun x=>wt s x*f x) p volume := by
  obtain ⟨C,hC⟩:=isCompact_Icc (α:=ℝ) (a:=0) (b:=1) |>.exists_bound_of_continuousOn
    (wt_growth (E:=ℝ) s).1.continuous.continuousOn
  apply hf.of_le_mul (c:=C) ((wt_growth _).1.continuous.aestronglyMeasurable.mul hf.1)
  filter_upwards with x
  by_cases hx:x∈Icc (0:ℝ) 1
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  · simp [hs x hx]

theorem packet_support (a:ℝ) (x:ℝ) (hx:x∉Icc (0:ℝ) 1) : packet a x=0 :=
  indicator_of_notMem (fun h=>hx ⟨h.1.le,h.2.le⟩) _

noncomputable def seed : Lp ℂ 2 (volume:Measure ℝ) :=
  ((packet_two (-(1/3))).2 (by norm_num)).toLp _

theorem seed_ae : ⇑seed=ᵐ[volume] packet (-(1/3)) := MemLp.coeFn_toLp _

noncomputable def doubleSeed : Lp ℂ 1 (volume:Measure ℝ) := prod seed seed

theorem doubleSeed_ae : ⇑doubleSeed=ᵐ[volume] packet (-(2/3)) := by
  filter_upwards [prod_ae seed seed,seed_ae] with x hh hx
  change prod seed seed x=packet _ x
  rw [hh,hx,packet_mul]
  norm_num

theorem seed_weight (s:ℝ) : MemLp (fun x=>wt s x*packet (-(1/3)) x) 2 volume :=
  supported_weight _ ((packet_two _).2 (by norm_num)) (packet_support _)

theorem seed_all (s:ℝ) : MemSobolev s 2 (𝓕⁻ (seed:𝓢'(ℝ,ℂ))) := by
  apply memSobolev_iff_exists_smulLeftCLM_fourier.mpr
  refine ⟨(seed_weight s).toLp _,?_⟩
  rw [fourier_fourierInv_eq]
  apply mult_embed s
  filter_upwards [(seed_weight s).coeFn_toLp,seed_ae] with x hx hu
  simpa only [hu] using hx

theorem doubleSeed_weight (r:ℝ) : MemLp (fun x=>wt r x * packet (-(2/3)) x) 1 volume :=
  supported_weight _ ((Lp.memLp doubleSeed).ae_eq doubleSeed_ae) (packet_support _)

theorem seed_agreement (s t:ℝ) :
    HasProduct s t (𝓕⁻ (seed:𝓢'(ℝ,ℂ))) (𝓕⁻ (seed:𝓢'(ℝ,ℂ))) (𝓕⁻ (doubleSeed:𝓢'(ℝ,ℂ))) := by
  let S:=(seed_weight s).toLp _
  let T:=(seed_weight t).toLp _
  refine ⟨S,T,?_,?_,?_⟩ <;> unfold weightedFourier <;> rw [fourier_fourierInv_eq]
  · apply mult_embed s
    filter_upwards [(seed_weight s).coeFn_toLp,seed_ae] with x hx hu
    simpa only [S,hu] using hx
  · apply mult_embed t
    filter_upwards [(seed_weight t).coeFn_toLp,seed_ae] with x hx hu
    simpa only [T,hu] using hx
  · apply mult_embed (s+t)
    filter_upwards [prod_ae S T,(seed_weight s).coeFn_toLp,(seed_weight t).coeFn_toLp,doubleSeed_ae]
      with x hx hs ht hh
    change S x=_ at hs
    change T x=_ at ht
    rw [hx,hs,ht,hh,wt_add]
    have hp:=packet_mul (-(1/3)) (-(1/3)) x
    norm_num at hp
    rw [←hp]
    ring

theorem doubleSeed_none (r:ℝ) : ¬MemSobolev r 2 (𝓕⁻ (doubleSeed:𝓢'(ℝ,ℂ))) := by
  intro hr
  obtain ⟨u,hu⟩:=memSobolev_iff_exists_smulLeftCLM_fourier.mp hr
  rw [fourier_fourierInv_eq] at hu
  let v:=(doubleSeed_weight r).toLp _
  have hv:smulLeftCLM ℂ (wt r) (doubleSeed:𝓢'(ℝ,ℂ))=v := by
    apply mult_embed
    filter_upwards [(doubleSeed_weight r).coeFn_toLp,doubleSeed_ae] with x hx hw
    simpa only [v,hw] using hx
  have huv:=embed_ae (hu.symm.trans hv)
  have hp:MemLp (fun x=>wt r x*packet (-(2/3)) x) 2 volume :=
    (Lp.memLp u).ae_eq (huv.trans (doubleSeed_weight r).coeFn_toLp)
  have hu0:=supported_weight (-r) hp (fun x hx=>by simp [packet_support _ x hx])
  have ha:MemLp (packet (-(2/3))) 2 volume := by
    apply hu0.ae_eq
    filter_upwards with x
    change wt (-r) x*(wt r x*_) = _
    rw [←mul_assoc,wt_cancel,one_mul]
  have := (packet_two _).mp ha
  norm_num at this

end SobolevConvolution


end

section
namespace SobolevConvolution
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Real
open scoped SchwartzMap ENNReal BoundedContinuousFunction FourierTransform

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem inverse_L1_regular (w:Lp ℂ 1 (volume:Measure E)) :
    ∃ k:E →ᵇ ℂ, Tendsto k (cocompact E) (𝓝 0) ∧
      ∀ φ:𝓢(E,ℂ), (𝓕⁻ (w:𝓢'(E,ℂ))) φ=∫ x, φ x*k x := by
  refine ⟨Lp.fourierTransformInv w,?_,?_⟩
  · have ht : Tendsto (𝓕 (w:E→ℂ)) (cocompact E) (𝓝 0) :=
      tendsto_integral_exp_inner_smul_cocompact _
    change Tendsto (fun x=>Lp.fourierTransformInv w x) _ _
    simp only [Lp.fourierTransformInv_apply,Real.fourierInv_eq_fourier_neg]
    exact
      ht.comp (Homeomorph.neg E).toCocompactMap.cocompact_tendsto'
  · intro φ
    simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
      smul_eq_mul,Lp.fourierTransformInv_apply]
    have h:=VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=volume) (ν:=volume) (L:= -(innerₗ E))
      continuous_fourierChar continuous_inner.neg φ.integrable (L1.integrable_coeFn w)
    simpa [SchwartzMap.fourierInv_coe,Real.fourierInv_eq, VectorFourier.fourierIntegral,
      smul_eq_mul,real_inner_comm] using h

theorem continuous_when_nonneg {s t:ℝ} {f g h:𝓢'(E,ℂ)} (hst:0 ≤ s+t)
    (hh:HasProduct s t f g h) : ∃ k:E →ᵇ ℂ, Tendsto k (cocompact E) (𝓝 0) ∧
      ∀ φ:𝓢(E,ℂ), h φ=∫ x,φ x*k x := by
  obtain ⟨w,hw⟩:=fourier_repr_nonneg hst hh
  have he:h=𝓕⁻ (w:𝓢'(E,ℂ)) := by rw [←hw,fourierInv_fourier_eq]
  rw [he]
  exact inverse_L1_regular w

end SobolevConvolution


end

section
namespace SobolevConvolution
variable {E:Type*} [NormedAddCommGroup E]

theorem quad_add_bound (x y:E) :
    1+‖x+y‖^2 ≤ 2*(1+‖x‖^2)*(1+‖y‖^2) := by
  have ht:=norm_add_le x y
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖*‖y‖),
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ ‖x‖+‖y‖+‖x+y‖ by positivity)]

theorem weight_positive (s:ℝ) (x:E) : 0<‖wt s x‖ := by
  rw [wt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  positivity

theorem weight_order_mono {a b:ℝ} (h:a≤b) (x:E) : ‖wt a x‖≤‖wt b x‖ := by
  simp only [wt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos
    (show 0<1+‖x‖^2 by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖x‖]) (by linarith)

theorem weight_norm (s:ℝ) (x:E) : ‖wt s x‖=(1+‖x‖^2)^(s/2) := by
  simp [wt,abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0<1+‖x‖^2) _)]
theorem peetre_pos {s:ℝ} (hs:0 ≤ s) (x y:E) :
    ‖wt s (x+y)‖ ≤ 2^(s/2)*‖wt s x‖*‖wt s y‖ := by
  simp only [weight_norm]
  convert Real.rpow_le_rpow (by positivity) (quad_add_bound x y) (show 0 ≤ s/2 by linarith) using 1
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]

theorem inv_wt (s:ℝ) (x:E) : ‖wt (-s) x‖=(‖wt s x‖)⁻¹ := by
  simp [wt,neg_div,Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2)]

theorem peetre (s:ℝ) (x y:E) :
    ‖wt s x‖ ≤ 2^(|s|/2)*‖wt s y‖*‖wt |s| (x-y)‖ := by
  by_cases hs:0 ≤ s
  · rw [abs_of_nonneg hs]
    simpa [add_sub_cancel] using peetre_pos hs y (x-y)
  · have hs':0 ≤ -s := by linarith
    rw [abs_of_nonpos (le_of_not_ge hs)]
    have h:=peetre_pos hs' x (y-x)
    have hz:‖wt (-s) (y-x)‖=‖wt (-s) (x-y)‖ := by rw [weight_norm,weight_norm,norm_sub_rev]
    rw [add_sub_cancel,hz,inv_wt,inv_wt] at h
    have hx:=weight_positive s x
    have hy:=weight_positive s y
    field_simp [hx.ne',hy.ne'] at h
    simpa only [neg_div,mul_comm,mul_left_comm,mul_assoc] using h

end SobolevConvolution


end

section
namespace SobolevConvolution
open MeasureTheory FourierTransform TemperedDistribution ComplexConjugate
open scoped SchwartzMap ENNReal ComplexConjugate InnerProductSpace Convolution
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem l2_test_rep (D:𝓢'(E,ℂ)) (hd:∃ C:ℝ,∀ φ:𝓢(E,ℂ), ‖D φ‖ ≤ C*‖φ.toLp 2 volume‖) :
    ∃ u:Lp ℂ 2 (volume:Measure E),D=(u:𝓢'(E,ℂ)) := by
  let T:=(SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure E)).toLinearMap
  let L:=D.toLinearMap.extendOfNorm T
  let u:=(InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume:Measure E))).symm L
  have hu:MemLp (fun x=>conj (u x)) 2 volume := by
    apply (Lp.memLp u).mono
    · exact Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    · filter_upwards with x
      simp
  refine ⟨hu.toLp _,?_⟩
  ext φ
  have he : L (φ.toLp 2 volume)=D φ :=
    LinearMap.extendOfNorm_eq (f:=D.toLinearMap) (e:=T)
      (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top) hd φ
  rw [←he,←InnerProductSpace.toDual_symm_apply,L2.inner_def,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume,hu.coeFn_toLp] with x hx hy
  change _=φ x*_
  simpa [u,hx,hy,RCLike.inner_apply] using (mul_comm (φ x) (conj (u x))).symm

theorem shifted_triple (K φ:𝓢(E,ℂ)) (y:E) :
    Integrable (fun z=>‖K z‖*‖φ (y-z)‖) ∧
    ∫ z, ‖K z‖*‖φ (y-z)‖ ≤ ‖K.toLp 2 volume‖*‖φ.toLp 2 volume‖ := by
  let m := volume.measurePreserving_sub_left y
  let k:= K.toLp 2 volume
  let v := Lp.compMeasurePreserving (fun z=>y-z) m (φ.toLp 2 volume)
  have hv : ⇑v=ᵐ[volume] fun z=>φ (y-z) :=
    (Lp.coeFn_compMeasurePreserving _ m).trans (m.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume))
  have he : (fun z=>‖prod k v z‖)=ᵐ[volume] fun z=>‖K z‖*‖φ (y-z)‖ := by
    filter_upwards [prod_ae k v,K.coeFn_toLp 2 volume,hv] with z hz hk hφ
    change k z=K z at hk
    rw [hz,hk,hφ,norm_mul]
  refine ⟨(L1.integrable_coeFn (prod k v)).norm.congr he,?_⟩
  rw [← integral_congr_ae he,←L1.norm_eq_integral_norm]
  simpa [k,v,Lp.norm_compMeasurePreserving] using prod_norm k v

noncomputable def W (r:ℝ) (φ:𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.smulLeftCLM ℂ (wt r) φ
theorem W_value (r:ℝ) (φ:𝓢(E,ℂ)) (x:E) : W r φ x=wt r x*φ x := by
  simp [W,wt_growth,smul_eq_mul]

noncomputable def kernelConst (r:ℝ) (K:𝓢(E,ℂ)) := (2:ℝ)^(|r|/2)*‖(W |r| K).toLp 2 volume‖

theorem modulated_test_bound (r:ℝ) (K φ:𝓢(E,ℂ)) (y:E) :
    ‖wt (-r) y * SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K (W r φ) y‖
      ≤ kernelConst r K*‖φ.toLp 2 volume‖ := by
  let C:ℝ:=2^(|r|/2)
  have hC:0≤C := by positivity
  have hb:=shifted_triple (W |r| K) φ y
  rw [SchwartzMap.convolution_apply,convolution_def,←integral_const_mul]
  calc
    _ ≤ ∫ z, ‖wt (-r) y * ((ContinuousLinearMap.mul ℂ ℂ) (K z) (W r φ (y-z)))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C*(‖W |r| K z‖*‖φ (y-z)‖) := by
      apply integral_mono_of_nonneg
      · filter_upwards with z
        exact norm_nonneg _
      · exact hb.1.const_mul C
      · filter_upwards with z
        have hp:=peetre r (y-z) y
        have hz:‖wt |r| (y-z-y)‖=‖wt |r| z‖ := by simp [weight_norm,sub_sub_cancel_left]
        rw [hz] at hp
        have hpos:=weight_positive r y
        have hratio:‖wt (-r) y‖*‖wt r (y-z)‖ ≤ C*‖wt |r| z‖ := by
          rw [inv_wt,←div_eq_inv_mul,div_le_iff₀ hpos]
          simpa only [C,mul_assoc,mul_left_comm,mul_comm] using hp
        simp only [ContinuousLinearMap.mul_apply',W_value,norm_mul]
        convert mul_le_mul_of_nonneg_right hratio (mul_nonneg (norm_nonneg (K z)) (norm_nonneg (φ (y-z)))) using 1 <;> ring
    _ ≤ _ := by
      rw [integral_const_mul]
      simpa [kernelConst,C,mul_assoc] using mul_le_mul_of_nonneg_left hb.2 hC

theorem inverse_schwartz_mult (φ A:𝓢(E,ℂ)) :
    𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (φ:E→ℂ) (𝓕 A)) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ φ) A := by
  let B:=SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ φ) A
  have he : 𝓕 B=SchwartzMap.smulLeftCLM ℂ (φ:E→ℂ) (𝓕 A) := by
    dsimp only [B]
    rw [SchwartzMap.fourier_convolution,fourier_fourierInv_eq]
    ext x
    simp [SchwartzMap.smulLeftCLM_apply φ.hasTemperateGrowth,smul_eq_mul]
  rw [←he]
  exact fourierInv_fourier_eq B

theorem localized_L2 (r:ℝ) (h:𝓢'(E,ℂ)) (w:Lp ℂ 1 (volume:Measure E))
    (hw:weightedFourier r h=(w:𝓢'(E,ℂ))) (φ:𝓢(E,ℂ)) :
    MemSobolev r 2 (smulLeftCLM ℂ (φ:E→ℂ) h) := by
  have hh:𝓕 h=smulLeftCLM ℂ (wt (-r)) (w:𝓢'(E,ℂ)) := by
    rw [←hw]
    exact (wt_inverse _ _).symm
  apply memSobolev_iff_exists_smulLeftCLM_fourier.mpr
  apply l2_test_rep
  refine ⟨kernelConst r (𝓕⁻ φ)*‖w‖,?_⟩
  intro ψ
  let K:𝓢(E,ℂ):=𝓕⁻ φ
  let A:=W r ψ
  let B:=SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K A
  have hidentity :
      weightedFourier r (smulLeftCLM ℂ (φ:E→ℂ) h) ψ =
      ∫ y, (wt (-r) y * B y) * w y := by
    have hz:h=𝓕⁻ (smulLeftCLM ℂ (wt (-r)) (w:𝓢'(E,ℂ))) := by rw [←hh,fourierInv_fourier_eq]
    rw [hz]
    change (w:𝓢'(E,ℂ)) (W (-r) (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (φ:E→ℂ) (𝓕 A))))=_
    rw [inverse_schwartz_mult,Lp.toTemperedDistribution_apply]
    simp [W_value,B,K,smul_eq_mul]
  change ‖weightedFourier r (smulLeftCLM ℂ (φ:E→ℂ) h) ψ‖ ≤ _
  rw [hidentity]
  calc
    _ ≤ ∫ y, ‖(wt (-r) y*B y)*w y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (kernelConst r K*‖ψ.toLp 2 volume‖)*‖w y‖ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _=>norm_nonneg _
      · exact (L1.integrable_coeFn w).norm.const_mul _
      · apply ae_of_all
        intro y
        change ‖(wt (-r) y * B y) * w y‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (modulated_test_bound r K ψ y) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul,←L1.norm_eq_integral_norm]; dsimp [K]; ring

end SobolevConvolution

end

#print axioms SobolevConvolution.product_unique
#print axioms SobolevConvolution.agrees_schwartz
#print axioms SobolevConvolution.product_bound
#print axioms SobolevConvolution.continuous_when_nonneg
#print axioms SobolevConvolution.localized_L2
#print axioms SobolevConvolution.seed_agreement
#print axioms SobolevConvolution.doubleSeed_none

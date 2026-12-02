import Mathlib

section
namespace ChirpGaussian
open MeasureTheory Real FourierTransform Complex
open scoped ENNReal
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def coeff (a:ℝ) : ℂ := 1+a*I
noncomputable def kernel (a:ℝ) (x:E) : ℂ := Complex.exp (-(coeff a)*‖x‖^2)
noncomputable def amplitude (a:ℝ) (d:ℕ) : ℝ := (π/Real.sqrt (1+a^2))^((d:ℝ)/2)

theorem coeff_re (a:ℝ) : (coeff a).re=1 := by simp [coeff]
theorem coeff_sq (a:ℝ) : Complex.normSq (coeff a)=1+a^2 := by
  simp [coeff,Complex.normSq_apply,pow_two]
theorem coeff_norm (a:ℝ) : ‖coeff a‖=Real.sqrt (1+a^2) := by rw [Complex.norm_def,coeff_sq]
theorem kernel_norm (a:ℝ) (x:E) : ‖kernel a x‖=Real.exp (-‖x‖^2) := by
  simp [kernel,Complex.norm_exp,neg_mul,←Complex.ofReal_pow,Complex.mul_re,coeff_re]

theorem spectrum (a:ℝ) (w:E) : ‖𝓕 (kernel (E:=E) a) w‖ = amplitude a (Module.finrank ℝ E) *
    Real.exp (-π^2*‖w‖^2/(1+a^2)) := by
  unfold kernel
  rw [fourier_gaussian_innerProductSpace (show 0<(coeff a).re by rw [coeff_re]; norm_num),norm_mul]
  congr 1
  · change ‖((π:ℂ)/coeff a)^((Module.finrank ℝ E:ℂ)/2)‖=_
    rw [show (Module.finrank ℝ E:ℂ)/2=(((Module.finrank ℝ E:ℝ)/2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_real,norm_div,coeff_norm]
    simp [amplitude,abs_of_pos Real.pi_pos]
  · rw [Complex.norm_exp]
    congr 1
    simp [div_eq_mul_inv,←Complex.ofReal_pow,Complex.mul_re,Complex.inv_re,coeff_re,coeff_sq]

theorem spectrum_peak (a:ℝ) : IsGreatest (Set.range fun w:E=>‖𝓕 (kernel (E:=E) a) w‖)
    (amplitude a (Module.finrank ℝ E)) := by
  refine ⟨⟨0,by simp [spectrum]⟩,?_⟩
  rintro z ⟨w,rfl⟩
  change ‖𝓕 (kernel (E:=E) a) w‖ ≤ _
  rw [spectrum]
  apply mul_le_of_le_one_right (by unfold amplitude; positivity)
  apply Real.exp_le_one_iff.mpr
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg π) (sq_nonneg ‖w‖)]

end ChirpGaussian


end

section
namespace ChirpGaussian
open MeasureTheory Real FourierTransform Filter Topology Set
open scoped ENNReal SchwartzMap Convolution
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem kernel_L1 (a:ℝ) : Integrable (kernel (E:=E) a) := by
  unfold kernel
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (coeff a).re by rw [coeff_re];norm_num) 0 (0:E)

noncomputable def symbol (a:ℝ) : E→ℂ := 𝓕 (kernel (E:=E) a)
theorem symbol_cont (a:ℝ) : Continuous (symbol (E:=E) a) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (kernel_L1 a)
theorem symbol_bound (a:ℝ) (x:E) : ‖symbol a x‖≤amplitude a (Module.finrank ℝ E) :=
  (spectrum_peak a).2 ⟨x,rfl⟩
theorem symbol_Linf (a:ℝ) : MemLp (symbol (E:=E) a) ∞ volume :=
  memLp_top_of_bound (symbol_cont a).aestronglyMeasurable _ (ae_of_all _ (symbol_bound a))



noncomputable def M (a:ℝ) : Lp ℂ 2 (volume:Measure E) →L[ℂ] Lp ℂ 2 (volume:Measure E) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((symbol_Linf a).toLp _)

theorem M_ae (a:ℝ) (u:Lp ℂ 2 (volume:Measure E)) : ⇑(M a u)=ᵐ[volume] fun x=>symbol a x*u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) ((symbol_Linf a).toLp _) u,
    (symbol_Linf a).coeFn_toLp] with x hx hs
  exact hx.trans (by rw [hs];rfl)

theorem M_norm (a:ℝ) : ‖M (E:=E) a‖=amplitude a (Module.finrank ℝ E) := by
  let A:=amplitude a (Module.finrank ℝ E)
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by unfold amplitude;positivity)
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [M_ae a u] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (symbol_bound a x) (norm_nonneg _)
  · by_contra! h
    obtain ⟨b,hl,hr⟩:=exists_between h
    have hb:0 < b := (norm_nonneg _).trans_lt hl
    have h0:‖symbol (E:=E) a 0‖=A:=by simp [A,symbol,spectrum]
    have hopen:IsOpen {x:E| b < ‖symbol a x‖}:=isOpen_lt continuous_const (symbol_cont a).norm
    obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hopen 0 (show b<‖symbol a (0:E)‖ by rw [h0]; exact hr)
    let S:=Metric.ball (0:E) δ
    have hfin:volume S≠⊤:=Metric.isBounded_ball.measure_lt_top.ne
    let u:Lp ℂ 2 (volume:Measure E):=indicatorConstLp 2 Metric.isOpen_ball.measurableSet hfin (1:ℂ)
    have hu:0 < ‖u‖ := by
      dsimp only [u]
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      have hvol:0<volume S:=Metric.isOpen_ball.measure_pos _ ⟨0,Metric.mem_ball_self hδ⟩
      rw [norm_one,one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol.ne' hfin) _
    have hlower : ‖(b:ℂ) • u‖ ≤ ‖M a u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [M_ae a u,Lp.coeFn_smul (b:ℂ) u,indicatorConstLp_coeFn
        (p:=2) (hs:=Metric.isOpen_ball.measurableSet) (hμs:=hfin) (c:=(1:ℂ))]
        with x hx hs hi
      rw [hx,hs,Pi.smul_apply,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
      by_cases hy:x∈S
      · exact mul_le_mul_of_nonneg_right (hball hy).le (norm_nonneg _)
      · change u x=_ at hi
        rw [hi,indicator_of_notMem hy]
        simp
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hlower
    exact (not_le_of_gt hl) (le_of_mul_le_mul_right (hlower.trans ((M a).le_opNorm u)) hu)

noncomputable def conv (a:ℝ) : Lp ℂ 2 (volume:Measure E) →L[ℂ] Lp ℂ 2 (volume:Measure E) :=
  let e:=Lp.fourierTransformₗᵢ E ℂ
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L M a ∘L e.toContinuousLinearEquiv.toContinuousLinearMap

theorem conv_norm (a:ℝ) : ‖conv (E:=E) a‖=amplitude a (Module.finrank ℝ E) := by
  let e:=Lp.fourierTransformₗᵢ E ℂ
  rw [←M_norm]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖e.symm (M a (e f))‖≤_
    simpa using (M a).le_opNorm (e f)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have hh:=(conv (E:=E) a).le_opNorm (e.symm f)
    change ‖e.symm (M a (e (e.symm f)))‖ ≤ ‖conv a‖*‖e.symm f‖ at hh
    simpa using hh

theorem conv_agrees_on_schwartz (a:ℝ) (φ:𝓢(E,ℂ)) :
    ⇑(𝓕 (conv a (φ.toLp 2 volume)) : Lp ℂ 2 (volume:Measure E))=ᵐ[volume]
      𝓕 (kernel a ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ:E→ℂ)) := by
  let e:=Lp.fourierTransformₗᵢ E ℂ
  change ⇑(e (e.symm (M a (e (φ.toLp 2 volume)))))=ᵐ[volume] _
  rw [e.apply_symm_apply]
  change ⇑(M a (𝓕 (φ.toLp 2 volume)))=ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [M_ae a ((𝓕 φ).toLp 2 volume),(𝓕 φ).coeFn_toLp 2 volume] with x hx hy
  rw [hx,hy,Real.fourier_bilin_convolution_eq _ (kernel_L1 a) φ.integrable]
  rfl

end ChirpGaussian


end

section
namespace ChirpGaussian
open MeasureTheory Real FourierTransform Complex
open scoped ENNReal InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_test (a:ℝ) (x:E) :
    (∫ y,kernel a y*kernel (-a) (x-y)) =
    ((π:ℂ)/2)^((Module.finrank ℝ E:ℂ)/2) * Complex.exp (-(1+(a:ℂ)^2)*‖x‖^2/2) := by
  have he (y:E) :
      kernel a y*kernel (-a) (x-y) = Complex.exp (-coeff (-a)*‖x‖^2) *
      Complex.exp (-(2:ℂ)*‖y‖^2+(2*coeff (-a))*↑(inner ℝ x y)) := by
    rw [kernel,kernel,←Complex.exp_add,←Complex.exp_add]
    congr 1
    have hs:=congrArg Complex.ofReal (norm_sub_sq_real x y)
    push_cast at hs
    rw [hs]
    simp [coeff]
    ring
  simp only [he,integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0<(2:ℂ).re by norm_num)]
  rw [mul_left_comm,←Complex.exp_add]
  congr 2
  simp [coeff]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem gaussian_test_norm (a:ℝ) (x:E) :
    ‖∫ y,kernel a y*kernel (-a) (x-y)‖ =
    (π/2)^((Module.finrank ℝ E:ℝ)/2) * Real.exp (-((1+a^2)/2)*‖x‖^2) := by
  rw [gaussian_test,norm_mul]
  congr 1
  · rw [show (Module.finrank ℝ E:ℂ)/2=(((Module.finrank ℝ E:ℝ)/2:ℝ):ℂ) by push_cast; rfl,Complex.norm_cpow_real]
    simp [abs_of_pos Real.pi_pos]
  · rw [Complex.norm_exp]
    congr 1
    rw [show -(1+(a:ℂ)^2)*↑‖x‖^2/2=((-((1+a^2)/2)*‖x‖^2:ℝ):ℂ) by push_cast; ring]
    rfl

theorem finite_norm_test (a:ℝ) {q:ℝ≥0∞} (hq0:q≠0) (hq:q≠⊤) :
    lpNorm (fun x:E=>∫ y,kernel a y*kernel (-a) (x-y)) q volume =
    ((π/2)^((Module.finrank ℝ E:ℝ)/2*q.toReal) *
      (π/(((1+a^2)/2)*q.toReal))^((Module.finrank ℝ E:ℝ)/2))^q.toReal⁻¹ := by
  have hp:0<q.toReal:=ENNReal.toReal_pos hq0 hq
  have hm:Continuous (fun x:E=>∫ y,kernel a y*kernel (-a) (x-y)) := by
    simp only [gaussian_test]
    fun_prop
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq hm.aestronglyMeasurable]
  congr 1
  have he (x:E) :
      ‖∫ y,kernel a y*kernel (-a) (x-y)‖^q.toReal =
      (π/2)^((Module.finrank ℝ E:ℝ)/2*q.toReal) *
      Real.exp (-(((1+a^2)/2)*q.toReal)*‖x‖^2) := by
    rw [gaussian_test_norm,Real.mul_rpow (by positivity) (by positivity),
      ←Real.rpow_mul (by positivity),←Real.exp_mul]
    congr 2
    ring
  simp only [he,integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm
    (show 0<((1+a^2)/2)*q.toReal by positivity)]

end ChirpGaussian

end

#print axioms ChirpGaussian.conv_norm
#print axioms ChirpGaussian.conv_agrees_on_schwartz
#print axioms ChirpGaussian.finite_norm_test

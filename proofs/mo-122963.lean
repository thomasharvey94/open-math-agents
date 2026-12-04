import OMAStatements.S_mo_122963

/-!
Finite-sample PCA score calculations for Alexander Klein's question,
https://mathoverflow.net/questions/122963 (CC BY-SA 3.0).
Proofs: @thomasharvey94.
-/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory RealInnerProductSpace
noncomputable section
namespace OMA.S_mo_122963
namespace PCAScores

theorem paired (n : ℕ) (u : Fin n → ℝ) (M : ℝ) (center : ∑ i, u i = 0)
    (small : (∑ i, (u i)^2) < n*M^2) :
    (∑ i : Fin n × Bool, columnA M i) = 0 ∧
    (∑ i, columnB u i) = 0 ∧
    (∑ i, columnA M i * columnB u i) = 0 ∧
    (∑ i, (columnB u i)^2) < (∑ i : Fin n × Bool, (columnA M i)^2) ∧
    kurt (columnB u) = kurt u := by
  simp only [kurt, Fintype.sum_prod_type, Fintype.sum_bool, columnA, columnB,
    Bool.false_eq_true, ↓reduceIte, neg_add_cancel, add_neg_cancel, neg_mul,
    even_two.neg_pow, Finset.sum_const_zero, Finset.sum_add_distrib, center,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, true_and, zero_add,
    ← Finset.mul_sum, mul_zero]
  constructor
  · linarith
  · generalize (∑ i, u i^2) = s
    by_cases hs : s=0
    · simp [hs]
    · field_simp
      <;> ring

theorem sparse_kurt (k : ℕ) : (∑ i, sparse k i) = 0 ∧ kurt (sparse k) = (k+2:ℝ)/2 := by
  simp [sparse,kurt,Fin.sum_univ_succ]
  <;> ring

theorem balanced_kurt : kurt (fun b : Bool => if b then (1:ℝ) else -1) = 1 := by
  norm_num [kurt,Fintype.sum_bool]

end PCAScores

namespace PCAScores

private theorem normPDF {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x, betaPDFReal a b x) = 1 := by
  have pos (x : ℝ) : 0 ≤ betaPDFReal a b x := by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal,h]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos) (stronglyMeasurable_betaPDFReal (α:=a) (β:=b)).aestronglyMeasurable]
  change (∫⁻ x, betaPDF a b x).toReal = 1
  simp [lintegral_betaPDF_eq_one ha hb]

private theorem betaStep {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    beta (a+1) b = a/(a+b) * beta a b := by
  unfold beta
  rw [show a+1+b=a+b+1 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_add_one (add_pos ha hb).ne']
  field_simp [(add_pos ha hb).ne', (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']

private theorem raisePDF {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : ℝ) :
    x * betaPDFReal a b x = (a/(a+b))*betaPDFReal (a+1) b x := by
  by_cases h : 0 < x ∧ x < 1
  · rw [betaPDFReal, betaPDFReal, if_pos h, if_pos h, betaStep ha hb]
    rw [show a+1-1=(a-1)+1 by ring, Real.rpow_add h.1, Real.rpow_one]
    field_simp [(beta_pos ha hb).ne', ha.ne', (add_pos ha hb).ne']
  · simp [betaPDFReal,h]

theorem gaussianMoments (d : ℝ) (hd : 1 < d) :
    (∫ x, (d*x) * betaPDFReal (1/2) ((d-1)/2) x) = 1 ∧
    (∫ x, (d*x)^2 * betaPDFReal (1/2) ((d-1)/2) x) = 3*d/(d+2) := by
  let a : ℝ := 1/2
  let b := (d-1)/2
  have ha : 0<a := by norm_num [a]
  have hb : 0<b := by dsimp [b]; linarith
  have ha' : 0<a+1 := by linarith
  have ha'' : 0<a+1+1 := by linarith
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d+2 := by linarith
  have step1 (x : ℝ) : (d*x)*betaPDFReal a b x =
      (d*(a/(a+b))) * betaPDFReal (a+1) b x := by rw [mul_assoc,raisePDF ha hb]; ring
  have step2 (x : ℝ) : (d*x)^2*betaPDFReal a b x =
      (d^2*(a/(a+b))*((a+1)/(a+1+b)))*betaPDFReal (a+1+1) b x := by
    calc _ = d^2*x*(x*betaPDFReal a b x) := by ring
         _ = d^2*(a/(a+b))*(x*betaPDFReal (a+1) b x) := by rw [raisePDF ha hb]; ring
         _ = _ := by rw [raisePDF ha' hb]; ring
  change (∫ x, (d*x)*betaPDFReal a b x) = 1 ∧ (∫ x, (d*x)^2*betaPDFReal a b x) = _
  simp_rw [step1,step2]
  rw [integral_const_mul,integral_const_mul,normPDF ha' hb,normPDF ha'' hb]
  have s : a+b=d/2 := by dsimp [a,b]; ring
  have t : a+1+b=(d+2)/2 := by dsimp [a,b]; ring
  rw [s,t]
  dsimp [a]
  constructor <;> field_simp <;> ring

end PCAScores

namespace PCARate

private lemma energy_nonneg {d : ℕ} (g : Fin d → ℝ) : 0 ≤ energy g := by
  unfold energy
  positivity

theorem pointwise_total {d : ℕ} (hd : 0<d) (g : Fin d → ℝ) :
    (∑ j, errSq g j) ≤ (energy g-d)^2 / d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he := energy_nonneg g
  have hs (i : Fin d) : errSq g i = (Real.sqrt d / Real.sqrt (energy g) - 1)^2 * (g i)^2 := by
    unfold errSq sphereScore
    ring
  simp_rw [hs]
  rw [← Finset.mul_sum]
  change _ * energy g ≤ _
  by_cases he0 : energy g = 0
  · rw [he0, mul_zero]; positivity
  have hr : 0 < Real.sqrt (energy g) := Real.sqrt_pos.2 (lt_of_le_of_ne he (Ne.symm he0))
  have hrd := Real.sq_sqrt hd'.le
  have hre := Real.sq_sqrt he
  have hh : (Real.sqrt d / Real.sqrt (energy g) - 1)^2 * energy g =
      (Real.sqrt d-Real.sqrt (energy g))^2 := by
    conv_lhs => rhs; rw [← hre]
    field_simp
  rw [hh, le_div_iff₀ hd']
  rw [← hrd, ← hre]
  have hfac (a b : ℝ) : (a^2-b^2)^2 = (b-a)^2*(a+b)^2 := by ring
  rw [hfac]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [Real.sqrt_nonneg (energy g), Real.sqrt_nonneg d,
    mul_nonneg (Real.sqrt_nonneg (energy g)) (Real.sqrt_nonneg d)]

private theorem norm_second : ∫ x : ℝ, x^2 ∂normal = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

private theorem norm_fourth : ∫ x : ℝ, x^4 ∂normal = 3 := by
  let m := fun t : ℝ => Real.exp (t^2/2)
  have dm (t : ℝ) : HasDerivAt m (t * m t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;> dsimp [m] <;> ring
  have dm1 : deriv m = fun t => t*m t := funext fun t => (dm t).deriv
  have dm2 : deriv (fun t => t*m t) = fun t => (1+t^2)*m t := by
    ext t
    have h := ((hasDerivAt_id t).mul (dm t)).deriv
    rw [show (id : ℝ → ℝ)*m = (fun t => t*m t) by rfl] at h
    rw [h]
    dsimp
    ring
  have dm3 : deriv (fun t => (1+t^2)*m t) = fun t => (3*t+t^3)*m t := by
    ext t
    have h := (((hasDerivAt_const t 1).add ((hasDerivAt_id t).pow 2)).mul (dm t)).deriv
    rw [show ((fun _ : ℝ => (1:ℝ))+(id : ℝ → ℝ)^2)*m = (fun t => (1+t^2)*m t) by rfl] at h
    rw [h]
    dsimp
    ring
  have dm4 := ((((hasDerivAt_const (0:ℝ) 3).mul (hasDerivAt_id 0)).add
      ((hasDerivAt_id (0:ℝ)).pow 3)).mul (dm 0)).deriv
  rw [show (((fun _ : ℝ => (3:ℝ)) * id + (id:ℝ → ℝ)^3)*m) = (fun t => (3*t+t^3)*m t) by rfl] at dm4
  calc
    _ = iteratedDeriv 4 (mgf (fun x : ℝ => x) normal) 0 := by rw [iteratedDeriv_mgf_zero] <;> simp
    _ = iteratedDeriv 4 m 0 := by rw [mgf_fun_id_gaussianReal]; simp [m]
    _ = 3 := by
      rw [show iteratedDeriv 4 m = deriv (iteratedDeriv 3 m) from iteratedDeriv_succ,
        show iteratedDeriv 3 m = deriv (iteratedDeriv 2 m) from iteratedDeriv_succ,
        show iteratedDeriv 2 m = deriv (iteratedDeriv 1 m) from iteratedDeriv_succ,
        iteratedDeriv_one, dm1, dm2, dm3]
      simpa [m] using dm4

private lemma square_L2 : MemLp (fun x : ℝ => x^2) 2 normal := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  apply Integrable.of_integral_ne_zero
  have heq : (fun x : ℝ => (x^2)^2) = (fun x => x^4) := by ext; ring
  rw [heq, norm_fourth]
  norm_num

private lemma square_var : variance (fun x : ℝ => x^2) normal = 2 := by
  rw [variance_eq_sub square_L2]
  change (∫ x : ℝ, (x^2)^2 ∂normal) - (∫ x : ℝ, x^2 ∂normal)^2 = 2
  simp_rw [← pow_mul]
  rw [show 2*2 = 4 by decide, norm_fourth, norm_second]
  norm_num

theorem energy_mean (d : ℕ) : ∫ g, energy g ∂(product d) = d := by
  unfold energy product
  rw [integral_finsetSum]
  · simp only [integral_comp_eval (μ := fun _ : Fin d => normal) (f := fun x : ℝ => x^2)
      (Continuous.aestronglyMeasurable (by fun_prop)), norm_second,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _
    exact integrable_comp_eval (μ := fun _ : Fin d => normal) (i := i)
      (square_L2.integrable (by norm_num))

theorem radial_moment (d : ℕ) : (∫ g, (energy g - d)^2 ∂(product d)) = 2*d := by
  have h := variance_sum_pi (μ := fun _ : Fin d => normal)
    (X := fun _ : Fin d => fun x : ℝ => x^2) (fun _ => square_L2)
  have hx : (∑ i : Fin d, fun g : Fin d → ℝ => (g i)^2) = energy := by
    ext; simp [energy]
  have hm : Measurable (@energy d) := by unfold energy; fun_prop
  rw [hx, variance_eq_integral hm.aemeasurable, energy_mean] at h
  simpa [square_var, mul_comm] using h

private lemma err_integrable {d : ℕ} (hd : 0<d) (i : Fin d) :
    Integrable (fun g => errSq g i) (product d) := by
  have hr : Integrable (fun g : Fin d → ℝ => (energy g - d)^2) (product d) := by
    apply Integrable.of_integral_ne_zero
    rw [radial_moment]
    positivity
  apply (hr.div_const (d:ℝ)).mono'
  · unfold errSq sphereScore energy
    fun_prop
  · filter_upwards with g
    have h0 : 0 ≤ errSq g i := sq_nonneg _
    rw [Real.norm_of_nonneg h0]
    exact (Finset.single_le_sum (f := errSq g) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (pointwise_total hd g)

private lemma swap_error {d : ℕ} (i j : Fin d) :
    (∫ g, errSq g i ∂(product d)) = ∫ g, errSq g j ∂(product d) := by
  let e := Equiv.swap i j
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e
  have hperm (g : Fin d → ℝ) (a : Fin d) : p g (e a) = g a :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d => ℝ) e g a
  have he (g : Fin d → ℝ) : energy (p g) = energy g := by
    unfold energy
    rw [← Equiv.sum_comp e (fun a => (p g a)^2)]
    simp only [hperm]
  have hij : e i = j := Equiv.swap_apply_left _ _
  have herr (g : Fin d → ℝ) : errSq (p g) j = errSq g i := by
    unfold errSq sphereScore
    rw [he, ← hij, hperm]
  have hpres : MeasurePreserving p (product d) (product d) :=
    measurePreserving_piCongrLeft (fun _ : Fin d => normal) e
  simpa only [herr] using hpres.integral_comp' (fun g => errSq g j)

theorem mean_square_coupling {d : ℕ} (hd : 0<d) (i : Fin d) :
    (∫ g, (sphereScore g i-g i)^2 ∂(product d)) ≤ 2/(d : ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : Integrable (fun g : Fin d → ℝ => (energy g-d)^2) (product d) := by
    apply Integrable.of_integral_ne_zero
    rw [radial_moment]
    positivity
  have ht : (∫ g, ∑ j, errSq g j ∂(product d)) ≤
      ∫ g, (energy g-d)^2 / d ∂(product d) :=
    integral_mono (integrable_finsetSum _ (fun j _ => err_integrable hd j)) (hr.div_const _)
      (pointwise_total hd)
  rw [integral_finsetSum _ (fun j _ => err_integrable hd j), integral_div, radial_moment] at ht
  have hconst : (∑ j : Fin d, ∫ g, errSq g j ∂(product d)) =
      (d:ℝ) * ∫ g, errSq g i ∂(product d) := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => swap_error j i)]
    simp
  rw [hconst] at ht
  change (∫ g, errSq g i ∂(product d)) ≤ _
  apply (le_div_iff₀ hd').2
  field_simp at ht
  linarith

theorem coordinate_law {d : ℕ} (i : Fin d) :
    (product d).map (fun g => g i) = normal := (measurePreserving_eval _ i).map_eq

theorem direction_invariant {d : ℕ} (U : Space d ≃ₗᵢ[ℝ] Space d) :
    (directionLaw d).map U = directionLaw d := by
  have hm : Measurable (@direction d) := by unfold direction; fun_prop
  have hcomm : U ∘ direction = direction ∘ U := by
    ext z
    simp [direction]
  unfold directionLaw
  rw [Measure.map_map U.continuous.measurable hm, hcomm,
      ← Measure.map_map hm U.continuous.measurable, stdGaussian_map U]

theorem direction_support {d : ℕ} (hd : 0<d) : ∀ᵐ z ∂directionLaw d, ‖z‖ = 1 := by
  let _ : NullSingletonClass normal := nullSingletonClass_gaussianReal (by norm_num)
  have hm : Measurable (@direction d) := by unfold direction; fun_prop
  have hcoord : ∀ᵐ x : ℝ ∂normal, x ≠ 0 := normal.ae_ne 0
  let i : Fin d := ⟨0,hd⟩
  have hmap := coordinate_law i
  have hne : ∀ᵐ g : Fin d → ℝ ∂product d, g i ≠ 0 := by
    apply ae_of_ae_map (μ := product d) (p := fun x : ℝ => x ≠ 0)
      (f := fun g : Fin d → ℝ => g i) (measurable_pi_apply i).aemeasurable
    rw [hmap]
    exact hcoord
  have hlp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Space d) :=
    WithLp.measurable_toLp _ _
  unfold directionLaw
  rw [← map_pi_eq_stdGaussian, Measure.map_map hm hlp]
  apply (ae_map_iff (hm.comp hlp).aemeasurable (measurableSet_eq_fun continuous_norm.measurable
    (measurable_const : Measurable (fun _ : Space d => (1:ℝ))))).mpr
  filter_upwards [hne] with g hg
  have hn : WithLp.toLp 2 g ≠ 0 := by
    intro Hz
    apply hg
    simpa using congrArg (fun z : Space d => z i) Hz
  simp [Function.comp_apply, direction, norm_smul, hn]

theorem score_as_direction {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    sphereScore g i = Real.sqrt d * direction (WithLp.toLp 2 g) i := by
  have hn : Real.sqrt (energy g) = ‖(WithLp.toLp 2 g : Space d)‖ := by
    rw [show energy g = ‖(WithLp.toLp 2 g : Space d)‖ ^ 2 from
      (EuclideanSpace.real_norm_sq_eq _).symm, Real.sqrt_sq (norm_nonneg _)]
  simp [sphereScore, hn, direction, div_eq_mul_inv, mul_assoc]

theorem sampled_direction_law (d : ℕ) :
    (product d).map (fun g => direction (WithLp.toLp 2 g)) = directionLaw d := by
  have hm : Measurable (@direction d) := by unfold direction; fun_prop
  rw [show (fun g : Fin d → ℝ => direction (WithLp.toLp 2 g)) =
      direction ∘ WithLp.toLp 2 by rfl, ← Measure.map_map hm (WithLp.measurable_toLp _ _)]
  rw [map_pi_eq_stdGaussian]
  rfl

theorem rms_coupling {d : ℕ} (hd : 0<d) (i : Fin d) :
    Real.sqrt (∫ g, (sphereScore g i-g i)^2 ∂(product d)) ≤ Real.sqrt (2/(d:ℝ)) :=
  Real.sqrt_le_sqrt (mean_square_coupling hd i)

end PCARate

namespace PCAGeometry

private theorem ones_inner {n : ℕ} (x : E n) : ⟪ones n,x⟫ = ∑ i, x i := by
  simp [PiLp.inner_apply, ones]

private theorem ones_sq (n : ℕ) : ⟪ones n,ones n⟫ = n := by rw [ones_inner]; simp [ones]

theorem centered_iff {n : ℕ} (x : E n) : x ∈ H n ↔ ∑ i, x i = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ones_inner]

theorem rank_centered {n : ℕ} (hn : 0<n) : Module.finrank ℝ (H n) = n-1 := by
  have hne : ones n ≠ 0 := by
    intro h
    have hz := congrArg (fun x : E n => x ⟨0,hn⟩) h
    have hf : (1:ℝ) = 0 := hz
    norm_num at hf
  have hh := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones n)
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hh
  change 1 + Module.finrank ℝ (H n) = n at hh
  omega

theorem center_eq_projection {n : ℕ} (hn : 0<n) (x : E n) :
    center hn x = (H n).orthogonalProjectionOnto x := by
  apply ext_inner_right ℝ
  intro v
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪x - (⟪ones n,x⟫/n) • ones n, (v:E n)⟫ = ⟪x,(v:E n)⟫
  rw [inner_sub_left, real_inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property, mul_zero, sub_zero]

theorem center_shift {n : ℕ} (hn : 0<n) (x : E n) (a : ℝ) :
    center hn (x + a • ones n) = center hn x := by
  apply Subtype.ext
  change x + a • ones n - (⟪ones n,x+a • ones n⟫ / n) • ones n =
    x - (⟪ones n,x⟫ / n) • ones n
  rw [inner_add_right, real_inner_smul_right, ones_sq]
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [add_div, mul_div_cancel_right₀ _ h, add_smul]
  abel

theorem contrast_inner {n : ℕ} (hn : 0<n) (i : Fin n) (x : H n) :
    ⟪contrast hn i,x⟫ = (x:E n) i := by
  rw [contrast, center_eq_projection, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    EuclideanSpace.inner_single_left]
  simp

theorem contrast_norm_sq {n : ℕ} (hn : 0<n) (i : Fin n) :
    ‖contrast hn i‖^2 = 1 - 1/(n:ℝ) := by
  rw [← real_inner_self_eq_norm_sq, contrast_inner]
  simp [contrast, center, EuclideanSpace.inner_single_right, ones]

theorem coordinate_scaling {n : ℕ} (hn : 1<n) (i : Fin n) (x : H n) :
    Real.sqrt n * (x:E n) i =
      Real.sqrt ((n:ℝ)-1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i, x⟫ := by
  have hpos : 0<n := by omega
  have hnr : 1<(n:ℝ) := by exact_mod_cast hn
  have hs := contrast_norm_sq hpos i
  have hprod : Real.sqrt ((n:ℝ)-1) = Real.sqrt n * ‖contrast hpos i‖ := by
    have hsq : (Real.sqrt n * ‖contrast hpos i‖)^2 = (n:ℝ)-1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hs]
      field_simp
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hnz : ‖contrast hpos i‖ ≠ 0 := by
    intro hz
    rw [hz] at hs
    field_simp at hs
    linarith
  rw [hprod, real_inner_smul_left, contrast_inner]
  field_simp

theorem centered_gaussian {n : ℕ} (hn : 0<n) :
    (stdGaussian (E n)).map (center hn) = stdGaussian (H n) := by
  have he : center hn = (H n).orthogonalProjectionOnto :=
    funext (center_eq_projection hn)
  rw [he]
  apply Measure.ext_of_charFun
  ext t
  calc
    _ = charFun (stdGaussian (E n)) (t:E n) := by
      rw [charFun_apply, integral_map (H n).orthogonalProjectionOnto.continuous.aemeasurable (by fun_prop)]
      simp [charFun_apply]
    _ = _ := by simp [charFun_stdGaussian]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gram_rotation {p : ℕ} (U : V ≃ₗᵢ[ℝ] V) (X : Fin p → V) :
    gram (fun a => U (X a)) = gram X := by
  funext a b
  exact U.inner_map_map _ _

theorem score_rotation {p : ℕ} (U : V ≃ₗᵢ[ℝ] V) (X : Fin p → V)
    (load : (Fin p → Fin p → ℝ) → Fin p → ℝ) :
    normalized (score (fun a => U (X a)) (load (gram (fun a => U (X a))))) =
      U (normalized (score X (load (gram X)))) := by
  rw [gram_rotation]
  have h (v : Fin p → ℝ) : score (fun a => U (X a)) v = U (score X v) := by
    simp [score]
  simp [h, normalized]

theorem score_norm_eigen {p : ℕ} (X : Fin p → V) (v : Fin p → ℝ) (lambda : ℝ)
    (heig : ∀ a, ∑ b, gram X a b * v b = lambda * v a)
    (hnormal : ∑ a, (v a)^2 = 1) :
    ‖score X v‖^2 = lambda := by
  rw [← real_inner_self_eq_norm_sq]
  unfold score
  rw [sum_inner]
  simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right]
  calc
    _ = ∑ a, v a * (∑ b, gram X a b * v b) := by simp [gram, mul_comm]
    _ = _ := by
      simp_rw [heig]
      calc
        _ = lambda * ∑ a, (v a)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        _ = _ := by rw [hnormal, mul_one]

theorem contrast_norm {n : ℕ} (hn : 0<n) (i : Fin n) :
    ‖contrast hn i‖ = Real.sqrt (((n:ℝ)-1)/n) := by
  calc
    _ = Real.sqrt (‖contrast hn i‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by
      rw [contrast_norm_sq]
      congr 1
      have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp

theorem standardized_score {n p : ℕ} (hn : 1<n) (X : Fin p → H n)
    (v : Fin p → ℝ) (lambda : ℝ) (hpos : 0<lambda) (i : Fin n)
    (heig : ∀ a, ∑ b, gram X a b * v b = lambda * v a)
    (hload : ∑ a, (v a)^2 = 1) :
    ‖normalized (score X v)‖ = 1 ∧
    Real.sqrt n * ((score X v : H n) : E n) i / Real.sqrt lambda =
      Real.sqrt ((n:ℝ)-1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i,
        normalized (score X v)⟫ := by
  have hnorm := score_norm_eigen X v lambda heig hload
  have hs : Real.sqrt lambda = ‖score X v‖ := by rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hnz : ‖score X v‖ ≠ 0 := hs ▸ (Real.sqrt_pos.2 hpos).ne'
  constructor
  · simp only [normalized, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hnz
  · rw [hs, ← coordinate_scaling hn i (normalized (score X v))]
    simp [normalized, div_eq_mul_inv, mul_comm, mul_assoc]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem raw_centered_columns {n q : ℕ} (hn : 0<n) :
    MeasurePreserving (fun Z : Fin q → E n => fun b => center hn (Z b))
      (Measure.pi fun _ : Fin q => stdGaussian (E n))
      (Measure.pi fun _ : Fin q => stdGaussian (H n)) := by
  apply measurePreserving_pi
  intro i
  constructor
  · have h : center hn = (H n).orthogonalProjectionOnto := funext (center_eq_projection hn)
    rw [h]; exact (H n).orthogonalProjectionOnto.continuous.measurable
  · exact centered_gaussian hn

theorem gaussian_joint_rotation {p q : ℕ} (M : Fin p → Fin q → ℝ)
    (load : (Fin p → Fin p → ℝ) → Fin p → ℝ) (hload : Measurable load)
    (U : V ≃ₗᵢ[ℝ] V) :
    (Measure.pi fun _ : Fin q => stdGaussian V).map
      (fun Z => ((joint M load Z).1, U (joint M load Z).2)) =
    (Measure.pi fun _ : Fin q => stdGaussian V).map (joint M load) := by
  let rotate := fun Z : Fin q → V => fun b => U (Z b)
  have hpres : MeasurePreserving rotate (Measure.pi fun _ : Fin q => stdGaussian V)
      (Measure.pi fun _ : Fin q => stdGaussian V) :=
    measurePreserving_pi _ _ (fun _ => ⟨U.continuous.measurable, stdGaussian_map U⟩)
  have hm : Measurable (joint (V := V) M load) := by
    unfold joint gram score normalized mix
    fun_prop
  have hmix (Z : Fin q → V) : mix M (rotate Z) = fun a => U (mix M Z a) := by
    funext a
    simp [mix,rotate]
  have he : (fun Z => ((joint M load Z).1, U (joint M load Z).2)) = joint M load ∘ rotate := by
    funext Z
    simp only [Function.comp_apply, joint, hmix]
    rw [score_rotation, gram_rotation]
  rw [he, ← Measure.map_map hm hpres.measurable, hpres.map_eq]

theorem invariant_sphere_test (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ U : V ≃ₗᵢ[ℝ] V, μ.map U = μ) (hν : ∀ U : V ≃ₗᵢ[ℝ] V, ν.map U = ν)
    (sμ : ∀ᵐ x ∂μ, ‖x‖=1) (sν : ∀ᵐ y ∂ν, ‖y‖=1)
    (u : V) (hu : ‖u‖=1) (φ : BoundedContinuousFunction ℝ ℝ) :
    (∫ x, φ ⟪x,u⟫ ∂μ) = ∫ y, φ ⟪y,u⟫ ∂ν := by
  have same (ρ : Measure V) (hinv : ∀ U : V ≃ₗᵢ[ℝ] V, ρ.map U = ρ)
      (z : V) (hz : ‖z‖=1) :
      (∫ x, φ ⟪x,z⟫ ∂ρ) = ∫ x, φ ⟪x,u⟫ ∂ρ := by
    let U := (ℝ ∙ (z-u))ᗮ.reflection
    have hU : U z = u := Submodule.reflection_sub (hz.trans hu.symm)
    have hm : AEStronglyMeasurable (fun x : V => φ ⟪x,u⟫) (ρ.map U) :=
      (φ.continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    calc
      _ = ∫ x, φ ⟪U x,u⟫ ∂ρ := by simp only [← hU, U.inner_map_map]
      _ = ∫ x, φ ⟪x,u⟫ ∂(ρ.map U) := (integral_map U.continuous.aemeasurable hm).symm
      _ = _ := by rw [hinv U]
  have hInt : Integrable (Function.uncurry (fun x y : V => φ ⟪x,y⟫)) (μ.prod ν) := by
    apply Integrable.of_bound (C := ‖φ‖)
    · exact (φ.continuous.comp (continuous_fst.inner continuous_snd)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun xy => φ.norm_coe_le_norm _
  calc
    (∫ x, φ ⟪x,u⟫ ∂μ) = ∫ _ : V, (∫ x, φ ⟪x,u⟫ ∂μ) ∂ν := by simp
    _ = ∫ y, (∫ x, φ ⟪x,y⟫ ∂μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [sν] with y hy
      exact (same μ hμ y hy).symm
    _ = ∫ x, (∫ y, φ ⟪x,y⟫ ∂ν) ∂μ := (integral_integral_swap hInt).symm
    _ = ∫ _ : V, (∫ y, φ ⟪y,u⟫ ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [sμ] with x hx
      simpa only [real_inner_comm x] using same ν hν x hx
    _ = _ := by simp

theorem invariant_sphere_coordinate_law (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ U : V ≃ₗᵢ[ℝ] V, μ.map U = μ) (hν : ∀ U : V ≃ₗᵢ[ℝ] V, ν.map U = ν)
    (sμ : ∀ᵐ x ∂μ, ‖x‖=1) (sν : ∀ᵐ y ∂ν, ‖y‖=1)
    (u : V) (hu : ‖u‖=1) :
    μ.map (fun x => ⟪x,u⟫) = ν.map (fun y => ⟪y,u⟫) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  have hm : Measurable (fun x : V => ⟪x,u⟫) := (continuous_id.inner continuous_const).measurable
  rw [integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable]
  exact invariant_sphere_test μ ν hμ hν sμ sν u hu φ

theorem pca_coordinate_law {p q : ℕ} (M : Fin p → Fin q → ℝ)
    (load : (Fin p → Fin p → ℝ) → Fin p → ℝ) (hload : Measurable load)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hν : ∀ U : V ≃ₗᵢ[ℝ] V, ν.map U = ν) (sν : ∀ᵐ z ∂ν, ‖z‖=1)
    (u : V) (hu : ‖u‖=1)
    (hnz : ∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian V),
      score (mix M Z) (load (gram (mix M Z))) ≠ 0) :
    (Measure.pi fun _ : Fin q => stdGaussian V).map
        (fun Z => ⟪(joint M load Z).2,u⟫) = ν.map (fun z => ⟪z,u⟫) := by
  let source := Measure.pi fun _ : Fin q => stdGaussian V
  let s := fun Z : Fin q → V => (joint M load Z).2
  let μ := source.map s
  have hj : Measurable (joint (V := V) M load) := by unfold joint gram score normalized mix; fun_prop
  have hmeas : Measurable s := measurable_snd.comp hj
  let _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hsupp : ∀ᵐ z ∂μ, ‖z‖=1 := by
    apply (ae_map_iff hmeas.aemeasurable (measurableSet_eq_fun continuous_norm.measurable
      (measurable_const : Measurable (fun _ : V => (1:ℝ))))).mpr
    filter_upwards [hnz] with Z hZ
    simp [s, joint, normalized, norm_smul, hZ]
  have hrot (U : V ≃ₗᵢ[ℝ] V) : μ.map U = μ := by
    have h := congrArg (Measure.map (Prod.snd : (_ × V) → V))
      (gaussian_joint_rotation (V := V) M load hload U)
    have hp : Measurable (fun Z : Fin q → V => ((joint M load Z).1, U (joint M load Z).2)) :=
      (measurable_fst.comp hj).prodMk (U.continuous.measurable.comp hmeas)
    rw [Measure.map_map measurable_snd hp, Measure.map_map measurable_snd hj] at h
    unfold μ
    rw [Measure.map_map U.continuous.measurable hmeas]
    exact h
  have hh := invariant_sphere_coordinate_law μ ν hrot hν hsupp sν u hu
  unfold μ at hh
  have hp : Measurable (fun z : V => ⟪z,u⟫) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hp hmeas] at hh
  exact hh

def contrastBasis {n : ℕ} (hn : 0<n) : E (n-1) ≃ₗᵢ[ℝ] H n := by
  rw [← rank_centered hn]
  exact (stdOrthonormalBasis ℝ (H n)).repr.symm

theorem gaussian_benchmark_coordinate {p q d : ℕ} (hd : 0<d) (A : E d ≃ₗᵢ[ℝ] V)
    (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ)
    (hload : Measurable load) (u : V) (hu : ‖u‖=1) (i : Fin d)
    (hnz : ∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian V),
      score (mix M Z) (load (gram (mix M Z))) ≠ 0) :
    (Measure.pi fun _ : Fin q => stdGaussian V).map
      (fun Z => ⟪(joint M load Z).2,u⟫) = (PCARate.directionLaw d).map (fun z => z i) := by
  let e : E d := EuclideanSpace.single i 1
  have he : ‖A e‖ = ‖u‖ := by simp [e, hu]
  let R := (ℝ ∙ (A e - u))ᗮ.reflection
  let T := A.trans R
  have hT : T e = u := Submodule.reflection_sub he
  let ν := (PCARate.directionLaw d).map T
  have hdir : Measurable (@PCARate.direction d) := by unfold PCARate.direction; fun_prop
  let _ : IsProbabilityMeasure (PCARate.directionLaw d) := Measure.isProbabilityMeasure_map hdir.aemeasurable
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map T.continuous.aemeasurable
  have hs : ∀ᵐ z ∂ν, ‖z‖=1 := by
    apply (ae_map_iff T.continuous.aemeasurable (measurableSet_eq_fun continuous_norm.measurable
      (measurable_const : Measurable (fun _ : V => (1:ℝ))))).mpr
    simpa using PCARate.direction_support hd
  have hr (U : V ≃ₗᵢ[ℝ] V) : ν.map U = ν := by
    let D := T.trans (U.trans T.symm)
    have hh := congrArg (Measure.map T) (PCARate.direction_invariant D)
    rw [Measure.map_map T.continuous.measurable D.continuous.measurable] at hh
    unfold ν
    rw [Measure.map_map U.continuous.measurable T.continuous.measurable]
    convert hh using 1
    congr 1
    funext x
    simp [D]
  rw [pca_coordinate_law M load hload ν hr hs u hu hnz]
  unfold ν
  have hp : Measurable (fun z : V => ⟪z,u⟫) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hp T.continuous.measurable]
  congr 1
  funext z
  simp [Function.comp_apply, ← hT, EuclideanSpace.inner_single_right, e]

theorem centered_pca_score_law {n p q : ℕ} (hn : 1<n)
    (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ)
    (hload : Measurable load) (i : Fin n) (j : Fin (n-1))
    (hnz : ∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian (H n)),
      score (mix M Z) (load (gram (mix M Z))) ≠ 0) :
    (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
        (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
      (PCARate.product (n-1)).map (fun g => PCARate.sphereScore g j) := by
  have hn' : 0<n := by omega
  let c := contrast hn' i
  let u := ‖c‖⁻¹ • c
  have hreal : (1:ℝ)<n := by exact_mod_cast hn
  have hnc : ‖c‖≠0 := by
    change ‖contrast hn' i‖≠0
    rw [contrast_norm]
    positivity
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hnc
  let d := n-1
  have hdcast : (d : ℝ) = (n:ℝ)-1 := by dsimp [d]; rw [Nat.cast_sub (by omega)]; simp
  have base := gaussian_benchmark_coordinate (by omega : 0<d) (contrastBasis hn') M load hload
      u hu j hnz
  have hj : Measurable (joint (V := H n) M load) := by unfold joint gram score normalized mix; fun_prop
  have hc : Measurable (fun Z => ⟪(joint M load Z).2,u⟫) :=
    ((measurable_snd.comp hj).inner measurable_const)
  have hp : Measurable (fun z : E d => z j) := by fun_prop
  have hm : Measurable (fun x : ℝ => Real.sqrt d * x) := measurable_const.mul measurable_id
  have hh := congrArg (Measure.map (fun x : ℝ => Real.sqrt d * x)) base
  rw [Measure.map_map hm hc, Measure.map_map hm hp] at hh
  calc
    _ = (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
        ((fun x : ℝ => Real.sqrt d * x) ∘ (fun Z => ⟪(joint M load Z).2,u⟫)) := by
      congr 1
      funext Z
      rw [coordinate_scaling hn i (joint M load Z).2]
      simp only [Function.comp_apply, hdcast, u, c, real_inner_comm (joint M load Z).2]
    _ = _ := hh
    _ = _ := by
      rw [← PCARate.sampled_direction_law]
      have hdmap : Measurable (fun g : Fin d → ℝ => PCARate.direction (WithLp.toLp 2 g)) :=
        (by unfold PCARate.direction; fun_prop)
      rw [Measure.map_map (hm.comp hp) hdmap]
      congr 1
      funext g
      exact (PCARate.score_as_direction g j).symm

end PCAGeometry

open PCARate
namespace SphericalMoments

local instance sphereProb (d : ℕ) : IsProbabilityMeasure (directionLaw d) := by
  apply Measure.isProbabilityMeasure_map
  unfold direction
  fun_prop

private def axis {d : ℕ} (i : Fin d) : Space d := EuclideanSpace.single i 1

private theorem polyInt {d : ℕ} (hd : 0<d) {f : Space d → ℝ} (h : Continuous f) :
    Integrable f (directionLaw d) := by
  have hs : ∀ᵐ z ∂directionLaw d, z ∈ Metric.sphere (0 : Space d) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using direction_support hd
  have hi := h.continuousOn.integrableOn_compact (μ := directionLaw d) (isCompact_sphere (0 : Space d) 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

private def moment {d : ℕ} (k : ℕ) (v : Space d) :=
  ∫ x, ⟪x,v⟫^k ∂directionLaw d

private theorem moment_eq {d : ℕ} (k : ℕ) (v w : Space d) (h : ‖v‖=‖w‖) :
    moment k v = moment k w := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have hU : U v = w := Submodule.reflection_sub h
  have hm : Measurable (fun x : Space d => ⟪x,w⟫^k) := (continuous_id.inner continuous_const).pow k |>.measurable
  unfold moment
  calc
    _ = ∫ x, ⟪U x,w⟫^k ∂directionLaw d := by simp only [← hU, U.inner_map_map]
    _ = ∫ x, ⟪x,w⟫^k ∂(directionLaw d).map U :=
      (integral_map U.continuous.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [direction_invariant]

private theorem coord_moment {d : ℕ} (k : ℕ) (i : Fin d) :
    moment k (axis i) = ∫ x, (x i)^k ∂directionLaw d := by simp [moment,axis,EuclideanSpace.inner_single_right]

private theorem coord_same {d : ℕ} (k : ℕ) (i j : Fin d) :
    (∫ x, (x i)^k ∂directionLaw d) = ∫ x, (x j)^k ∂directionLaw d := by
  rw [← coord_moment, ← coord_moment]
  exact moment_eq k _ _ (by simp [axis])

private theorem scaled_moment {d : ℕ} (k : ℕ) (a : ℝ) (v : Space d) :
    moment k (a • v) = a^k * moment k v := by
  simp only [moment, real_inner_smul_right, mul_pow, integral_const_mul]

theorem sphere_first {d : ℕ} (i : Fin d) : (∫ x, x i ∂directionLaw d) = 0 := by
  have h := moment_eq 1 (axis i) ((-1:ℝ) • axis i) (by simp)
  rw [scaled_moment,coord_moment] at h
  simp only [pow_one, neg_one_mul] at h
  linarith

theorem sphere_second {d : ℕ} (hd : 0<d) (i : Fin d) :
    (∫ x, (x i)^2 ∂directionLaw d) = 1/d := by
  have ha : (∫ x, ∑ j, (x j)^2 ∂directionLaw d) = 1 := by
    calc
      _ = ∫ _ : Space d, (1:ℝ) ∂directionLaw d := by
        apply integral_congr_ae
        filter_upwards [direction_support hd] with x hx
        rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
      _ = _ := by simp
  rw [integral_finsetSum _ (fun j _ => polyInt hd (by fun_prop))] at ha
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => coord_same 2 j i)] at ha
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  apply (eq_div_iff (by exact_mod_cast hd.ne' : (d:ℝ)≠0)).2
  linarith

private theorem axis_ortho {d : ℕ} (i j : Fin d) (h : i ≠ j) :
    ⟪axis i,axis j⟫ = 0 := by
  simp [axis, EuclideanSpace.inner_single_left, h]

private theorem fourth_mix {d : ℕ} (hd : 0<d) (i j : Fin d) (hij : i ≠ j) :
    3*(∫ x, (x i)^2*(x j)^2 ∂directionLaw d) = ∫ x, (x i)^4 ∂directionLaw d := by
  let a := axis i
  let b := axis j
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn (t : ℝ) (ht : t^2=1) : ‖a+t•b‖ = ‖r•a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_right, axis_ortho i j hij, norm_smul, norm_smul]
    norm_num [a,b,axis,ht,hr,Real.norm_eq_abs]
  have hplus := moment_eq 4 (a+(1:ℝ)•b) (r•a) (hn 1 (by norm_num))
  have hminus := moment_eq 4 (a+(-1:ℝ)•b) (r•a) (hn (-1) (by norm_num))
  have hr4 : r^4=4 := by nlinarith [sq_nonneg r, congrArg (fun t : ℝ => t^2) hr]
  have hpos : (∫ x, (x i+x j)^4 ∂directionLaw d) = 4*(∫ x, (x i)^4 ∂directionLaw d) := by
    rw [scaled_moment, hr4, coord_moment] at hplus
    simpa [moment,a,b,axis,inner_add_right,EuclideanSpace.inner_single_right] using hplus
  have hneg : (∫ x, (x i-x j)^4 ∂directionLaw d) = 4*(∫ x, (x i)^4 ∂directionLaw d) := by
    rw [scaled_moment, hr4, coord_moment] at hminus
    simpa [moment,a,b,axis,inner_sub_right,inner_add_right,EuclideanSpace.inner_single_right,sub_eq_add_neg] using hminus
  have iden (x : Space d) :
      (x i+x j)^4+(x i-x j)^4 = 2*(x i)^4+2*(x j)^4+12*((x i)^2*(x j)^2) := by ring
  have hh := congrArg (fun f : Space d → ℝ => ∫ x, f x ∂directionLaw d) (funext iden)
  dsimp only at hh
  rw [integral_add (polyInt hd (by fun_prop)) (polyInt hd (by fun_prop)),
      integral_add (polyInt hd (by fun_prop)) (polyInt hd (by fun_prop)),
      integral_add (polyInt hd (by fun_prop)) (polyInt hd (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, hpos, hneg, coord_same 4 j i] at hh
  linarith

theorem sphere_fourth {d : ℕ} (hd : 0<d) (i : Fin d) :
    (∫ x, (x i)^4 ∂directionLaw d) = 3/((d:ℝ)*(d+2)) := by
  let A := ∫ x, (x i)^4 ∂directionLaw d
  let B := fun j : Fin d => ∫ x, (x i)^2*(x j)^2 ∂directionLaw d
  have each (j : Fin d) : 3*B j = A + if j=i then 2*A else 0 := by
    by_cases h : j=i
    · subst j
      have hpoly (x : Space d) : (x i)^2*(x i)^2=(x i)^4 := by ring
      simp only [B,A,hpoly,if_true]
      ring
    · simp only [if_neg h, add_zero]
      exact fourth_mix hd i j (Ne.symm h)
  have hrow : ∑ j, B j = ∫ x, (x i)^2 ∂directionLaw d := by
    unfold B
    rw [← integral_finsetSum _ (fun j _ => polyInt hd (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [direction_support hd] with x hx
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow, mul_one]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  rw [← Finset.mul_sum, hrow, sphere_second hd i, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  change A = _
  have hdp : (0:ℝ)<d := by exact_mod_cast hd
  field_simp at hsum ⊢
  nlinarith

theorem score_moment {d : ℕ} (k : ℕ) (i : Fin d) :
    (∫ g, (sphereScore g i)^k ∂(product d)) =
      (Real.sqrt d)^k * ∫ x, (x i)^k ∂directionLaw d := by
  have hm : Measurable (fun g : Fin d → ℝ => direction (WithLp.toLp 2 g)) := by
    unfold direction; fun_prop
  have hc : Measurable (fun x : Space d => (x i)^k) := by fun_prop
  rw [← sampled_direction_law, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [score_as_direction, mul_pow, integral_const_mul]

/-- For one actual standardized spherical/PCA score, the signed mean is zero,
the variance is one, and the non-excess kurtosis is 3d/(d+2). -/
theorem actual_score_moments {d : ℕ} (hd : 0<d) (i : Fin d) :
    (∫ g, sphereScore g i ∂(product d)) = 0 ∧
    (∫ g, (sphereScore g i)^2 ∂(product d)) = 1 ∧
    (∫ g, (sphereScore g i)^4 ∂(product d)) = 3*d/(d+2) := by
  have hn : (0:ℝ)<d := by exact_mod_cast hd
  have h4 : (Real.sqrt d)^4 = (d:ℝ)^2 := by
    rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt hn.le]
  refine ⟨?_,?_,?_⟩
  · simpa [sphere_first] using score_moment 1 i
  · rw [score_moment, Real.sq_sqrt hn.le, sphere_second hd i]
    field_simp
  · rw [score_moment, h4, sphere_fourth hd i]
    field_simp

end SphericalMoments


section
open MeasureTheory ProbabilityTheory PCARate Polynomial
open scoped BigOperators RealInnerProductSpace Polynomial
namespace SphericalRecurrence

local instance sphereProb (d : ℕ) : IsProbabilityMeasure (directionLaw d) := by
  apply Measure.isProbabilityMeasure_map
  unfold direction
  fun_prop

private def axis {d : ℕ} (i : Fin d) : Space d := EuclideanSpace.single i 1

private theorem polyInt {d : ℕ} (hd : 0<d) {f : Space d → ℝ} (h : Continuous f) :
    Integrable f (directionLaw d) := by
  have hs : ∀ᵐ z ∂directionLaw d, z ∈ Metric.sphere (0 : Space d) 1 := by
    simpa only [mem_sphere_zero_iff_norm] using direction_support hd
  have hi := h.continuousOn.integrableOn_compact (μ := directionLaw d) (isCompact_sphere (0 : Space d) 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

private def moment {d : ℕ} (k : ℕ) (v : Space d) :=
  ∫ x, ⟪x,v⟫^k ∂directionLaw d

private theorem moment_eq {d : ℕ} (k : ℕ) (v w : Space d) (h : ‖v‖=‖w‖) :
    moment k v = moment k w := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have hU : U v = w := Submodule.reflection_sub h
  have hm : Measurable (fun x : Space d => ⟪x,w⟫^k) := (continuous_id.inner continuous_const).pow k |>.measurable
  unfold moment
  calc
    _ = ∫ x, ⟪U x,w⟫^k ∂directionLaw d := by simp only [← hU, U.inner_map_map]
    _ = ∫ x, ⟪x,w⟫^k ∂(directionLaw d).map U :=
      (integral_map U.continuous.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [direction_invariant]

private theorem coord_moment {d : ℕ} (k : ℕ) (i : Fin d) :
    moment k (axis i) = ∫ x, (x i)^k ∂directionLaw d := by simp [moment,axis,EuclideanSpace.inner_single_right]

private theorem coord_same {d : ℕ} (k : ℕ) (i j : Fin d) :
    (∫ x, (x i)^k ∂directionLaw d) = ∫ x, (x j)^k ∂directionLaw d := by
  rw [← coord_moment, ← coord_moment]
  exact moment_eq k _ _ (by simp [axis])

private theorem scaled_moment {d : ℕ} (k : ℕ) (a : ℝ) (v : Space d) :
    moment k (a • v) = a^k * moment k v := by
  simp only [moment, real_inner_smul_right, mul_pow, integral_const_mul]

private theorem axis_ortho {d : ℕ} (i j : Fin d) (h : i ≠ j) :
    ⟪axis i,axis j⟫ = 0 := by
  simp [axis, EuclideanSpace.inner_single_left, h]

/-- The even moment of a coordinate in the normalized Gaussian direction law. -/
def evenMoment {d : ℕ} (i : Fin d) (k : ℕ) : ℝ :=
  ∫ x, (x i)^(2*k) ∂directionLaw d

private def mixed {d : ℕ} (i j : Fin d) (n m : ℕ) : ℝ :=
  ∫ x, (x i)^(n-m)*(x j)^m ∂directionLaw d

private theorem rotated {d : ℕ} (i j : Fin d) (hij : i ≠ j) (k : ℕ) (t : ℝ) :
    (∫ x, (x i + t*x j)^(2*k) ∂directionLaw d) = (1+t^2)^k * evenMoment i k := by
  let a := axis i
  let b := axis j
  let r := Real.sqrt (1+t^2)
  have hr : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hn : ‖a+t•b‖ = ‖r•a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_right, axis_ortho i j hij, norm_smul, norm_smul]
    simp [a,b,axis, Real.norm_eq_abs, hr]
  have h := moment_eq (2*k) (a+t•b) (r•a) hn
  rw [scaled_moment, pow_mul, hr, coord_moment] at h
  simpa [a,b,axis,moment,evenMoment,inner_add_right,real_inner_smul_right,
    EuclideanSpace.inner_single_right] using h

private def leftPoly {d : ℕ} (i j : Fin d) (n : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (n+1), monomial m ((n.choose m : ℝ) * mixed i j n m)

private def rightPoly (k : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (k+1), monomial (2*m) ((k.choose m : ℝ)*a)

private theorem left_eval {d : ℕ} (hd : 0<d) (i j : Fin d) (n : ℕ) (t : ℝ) :
    (leftPoly i j n).eval t = ∫ x, (x i+t*x j)^n ∂directionLaw d := by
  rw [leftPoly, eval_finsetSum]
  simp only [eval_monomial]
  calc
    _ = ∑ m ∈ Finset.range (n+1),
        ∫ x, (t*x j)^m*(x i)^(n-m)*(n.choose m:ℝ) ∂directionLaw d := by
      apply Finset.sum_congr rfl
      intro m hm
      have hf (x : Space d) : (t*x j)^m*(x i)^(n-m)*(n.choose m:ℝ) =
          ((n.choose m:ℝ)*t^m)*((x i)^(n-m)*(x j)^m) := by rw [mul_pow]; ring
      simp_rw [hf]
      rw [integral_const_mul, mixed]
      ring
    _ = ∫ x, ∑ m ∈ Finset.range (n+1),
        (t*x j)^m*(x i)^(n-m)*(n.choose m:ℝ) ∂directionLaw d :=
      (integral_finsetSum _ (fun m _ => polyInt hd (by fun_prop))).symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall (fun x => by
        dsimp only
        rw [← add_pow, add_comm])

private theorem right_eval (k : ℕ) (a t : ℝ) :
    (rightPoly k a).eval t = (1+t^2)^k*a := by
  rw [rightPoly, eval_finsetSum, add_comm (1:ℝ), add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [eval_monomial, one_pow, mul_one, ← pow_mul]
  ring

private theorem left_coeff {d : ℕ} (i j : Fin d) (n : ℕ) (hn : 2≤n) :
    (leftPoly i j n).coeff 2 = (n.choose 2:ℝ)*mixed i j n 2 := by
  rw [leftPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem 2 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro m hm hne
    simp [coeff_monomial, hne]

private theorem right_coeff (k : ℕ) (a : ℝ) :
    (rightPoly (k+1) a).coeff 2 = (k+1:ℝ)*a := by
  rw [rightPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro m hm hne
    have hn : 2*m ≠ 2 := by omega
    simp [coeff_monomial, hn]

/-- The mixed moment from the quadratic coefficient of the rotation identity. -/
theorem mixed_recurrence {d : ℕ} (hd : 0<d) (i j : Fin d) (hij : i≠j) (k : ℕ) :
    (2*(k:ℝ)+1)*(∫ x, (x i)^(2*k)*(x j)^2 ∂directionLaw d) = evenMoment i (k+1) := by
  have hp : leftPoly i j (2*(k+1)) = rightPoly (k+1) (evenMoment i (k+1)) := by
    apply Polynomial.funext
    intro t
    rw [left_eval hd, right_eval, rotated i j hij]
  have hc := congrArg (fun p : ℝ[X] => p.coeff 2) hp
  change (leftPoly _ _ _).coeff 2 = (rightPoly _ _).coeff 2 at hc
  rw [left_coeff i j _ (by omega), right_coeff] at hc
  have hn := Nat.choose_succ_right_eq (2*(k+1)) 1
  simp only [Nat.choose_one_right, show 2*(k+1)-1=2*k+1 by omega] at hn
  have hn' : ((2*(k+1)).choose 2:ℝ)*2 = (2*((k:ℝ)+1))*(2*k+1) := by exact_mod_cast hn
  have hc' : ((2*(k+1)).choose 2:ℝ) = ((k:ℝ)+1)*(2*k+1) := by linarith
  rw [hc', mixed, show 2*(k+1)-2=2*k by omega, mul_assoc] at hc
  exact mul_left_cancel₀ (by positivity : (k:ℝ)+1≠0) hc

theorem evenMoment_zero {d : ℕ} (i : Fin d) : evenMoment i 0 = 1 := by simp [evenMoment]

/-- The complete even moment recurrence, including the one-dimensional sphere. -/
theorem coordinate_recurrence {d : ℕ} (hd : 0<d) (i : Fin d) (k : ℕ) :
    ((d:ℝ)+2*k)*evenMoment i (k+1) = (2*(k:ℝ)+1)*evenMoment i k := by
  let A := evenMoment i (k+1)
  let B := fun j : Fin d => ∫ x, (x i)^(2*k)*(x j)^2 ∂directionLaw d
  have each (j : Fin d) : (2*(k:ℝ)+1)*B j = A + if j=i then 2*(k:ℝ)*A else 0 := by
    by_cases h : j=i
    · subst j
      have hpoly (x : Space d) : (x i)^(2*k)*(x i)^2=(x i)^(2*(k+1)) := by
        rw [← pow_add, show 2*k+2=2*(k+1) by omega]
      simp only [B,A,evenMoment,hpoly,if_true]
      ring
    · simp only [if_neg h, add_zero]
      exact mixed_recurrence hd i j (Ne.symm h) k
  have hrow : ∑ j, B j = evenMoment i k := by
    unfold B evenMoment
    rw [← integral_finsetSum _ (fun j _ => polyInt hd (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [direction_support hd] with x hx
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow, mul_one]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  rw [← Finset.mul_sum, hrow, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  change ((d:ℝ)+2*k)*A=_
  linarith

end SphericalRecurrence
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace PCABetaLaw

private theorem exp_domain {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) : integrableExpSet id μ = univ := by
  apply eq_univ_of_forall
  intro t
  change Integrable (fun x : ℝ => Real.exp (t * x)) μ
  have hi := (show Continuous (fun x : ℝ => Real.exp (t*x)) by fun_prop).continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := (0:ℝ)) (b := 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at hi

/-- A law on the unit interval is uniquely determined by all its moments. -/
theorem unit_interval_determinate {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ k : ℕ, (∫ x, x^k ∂μ) = ∫ x, x^k ∂ν) : μ = ν := by
  have dm := exp_domain hμ
  have dn := exp_domain hν
  have sm := hasFPowerSeriesAt_mgf (X := id) (μ := μ) (v := 0) (by simp [dm])
  have sn := hasFPowerSeriesAt_mgf (X := id) (μ := ν) (v := 0) (by simp [dn])
  simp only [id_eq,zero_mul,Real.exp_zero,mul_one] at sm sn
  simp_rw [hm] at sm
  have he : mgf id μ =ᶠ[𝓝 (0 : ℝ)] mgf id ν := by
    filter_upwards [sm.eventually_hasSum_sub,sn.eventually_hasSum_sub] with x hx hy using hx.unique hy
  have am : AnalyticOnNhd ℝ (mgf id μ) univ := by simpa [dm] using (analyticOnNhd_mgf (X := id) (μ := μ))
  have an : AnalyticOnNhd ℝ (mgf id ν) univ := by simpa [dn] using (analyticOnNhd_mgf (X := id) (μ := ν))
  have ce := eqOn_complexMGF_of_mgf (am.eq_of_eventuallyEq an he)
  apply Measure.ext_of_complexMGF_id_eq
  exact funext fun z => ce (by simp [dm] : z.re ∈ interior (integrableExpSet id μ))

theorem beta_supported (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x ∈ Icc (0 : ℝ) 1 := by
  unfold betaMeasure
  have hp : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [ae_withDensity_iff hp]
  apply ae_of_all
  intro x hx
  constructor
  · by_contra! hn
    exact hx (betaPDF_eq_zero_of_nonpos hn.le)
  · by_contra! hn
    exact hx (betaPDF_eq_zero_of_one_le hn.le)

private theorem pdf_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases hx : 0<x ∧ x<1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal,hx]

private theorem weighted_density {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ) (x : ℝ) :
    x^k * betaPDFReal a b x = beta (a+k) b / beta a b * betaPDFReal (a+k) b x := by
  have hak : 0 < a+(k:ℝ) := by positivity
  by_cases hx : 0<x ∧ x<1
  · simp only [betaPDFReal,if_pos hx]
    rw [show a+(k:ℝ)-1=(a-1)+k by ring, Real.rpow_add hx.1, Real.rpow_natCast]
    field_simp [(beta_pos ha hb).ne', (beta_pos hak hb).ne']
  · simp [betaPDFReal,hx]

theorem beta_moment {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ) :
    (∫ x, x^k ∂betaMeasure a b) = beta (a+k) b / beta a b := by
  have hpos : 0 < a+(k:ℝ) := by positivity
  have repr (c : ℝ) (hc : 0<c) (f : ℝ → ℝ) :
      (∫ x, f x ∂betaMeasure c b) = ∫ x, f x * betaPDFReal c b x := by
    have hm : Measurable (betaPDF c b) := (measurable_betaPDFReal c b).ennreal_ofReal
    rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [betaPDF, ENNReal.toReal_ofReal (pdf_nonneg hc hb x), mul_comm])
  letI := isProbabilityMeasureBeta hpos hb
  have hnorm := repr (a+k) hpos (fun _ => 1)
  simp at hnorm
  rw [repr a ha, show (fun x => x^k * betaPDFReal a b x) = _ from funext (weighted_density ha hb k), integral_const_mul, ← hnorm, mul_one]

theorem beta_moment_recurrence {a b : ℝ} (ha : 0<a) (hb : 0<b) (k : ℕ) :
    (a+b+k) * (∫ x, x^(k+1) ∂betaMeasure a b) =
      (a+k) * ∫ x, x^k ∂betaMeasure a b := by
  rw [beta_moment ha hb, beta_moment ha hb, Nat.cast_add_one]
  have hak : 0<a+(k:ℝ) := by positivity
  have habk : 0<a+b+(k:ℝ) := by positivity
  unfold beta
  rw [show a+((k:ℝ)+1)=a+k+1 by ring, show a+k+1+b=a+b+k+1 by ring,
      show a+k+b=a+b+k by ring, Real.Gamma_add_one hak.ne', Real.Gamma_add_one habk.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
    (Real.Gamma_pos_of_pos habk).ne', habk.ne'] <;> ring

end PCABetaLaw
end

section
open MeasureTheory ProbabilityTheory Set PCARate PCABetaLaw
namespace PCABetaScore

def squareLaw {d : ℕ} (i : Fin d) : Measure ℝ :=
  (directionLaw d).map (fun x => (x i)^2)

private theorem square_moment {d : ℕ} (i : Fin d) (k : ℕ) :
    (∫ x, x^k ∂squareLaw i) = ∫ z, (z i)^(2*k) ∂directionLaw d := by
  rw [squareLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [pow_mul]

private theorem square_supported {d : ℕ} (hd : 0<d) (i : Fin d) :
    ∀ᵐ z ∂squareLaw i, z ∈ Icc (0:ℝ) 1 := by
  apply ae_map_iff (by fun_prop) measurableSet_Icc |>.2
  filter_upwards [direction_support hd] with x hx
  have he := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs,hx] at he
  exact ⟨sq_nonneg _,by nlinarith [sq_abs (x i), abs_nonneg (x i)]⟩

theorem square_beta_of_recurrence {d : ℕ} (hd : 1 < d) (i : Fin d)
    (hr : ∀ k : ℕ, ((d:ℝ)+2*k) * (∫ z, (z i)^(2*(k+1)) ∂directionLaw d) =
        (2*(k:ℝ)+1) * ∫ z, (z i)^(2*k) ∂directionLaw d) :
    squareLaw i = betaMeasure (1/2) (((d:ℝ)-1)/2) := by
  let a : ℝ := 1/2
  let b : ℝ := ((d:ℝ)-1)/2
  have hdim : 1 < (d:ℝ) := by exact_mod_cast hd
  have ha : 0<a := by norm_num [a]
  have hb : 0<b := by dsimp [b]; linarith
  letI : IsProbabilityMeasure (directionLaw d) := by
    apply Measure.isProbabilityMeasure_map
    unfold direction; fun_prop
  letI : IsProbabilityMeasure (squareLaw i) := Measure.isProbabilityMeasure_map (by fun_prop)
  letI := isProbabilityMeasureBeta ha hb
  change squareLaw i = betaMeasure a b
  apply unit_interval_determinate (square_supported (by omega) i) (beta_supported _ _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hr k
    rw [← square_moment, ← square_moment, ih] at hs
    have ht := beta_moment_recurrence ha hb k
    have ht' : ((d:ℝ)+2*k) * (∫ x, x^(k+1) ∂betaMeasure a b) =
        (2*(k:ℝ)+1) * ∫ x, x^k ∂betaMeasure a b := by
      convert congrArg (fun x : ℝ => 2*x) ht using 1 <;> dsimp [a,b] <;> ring
    have hpos : 0 < (d:ℝ)+2*k := by positivity
    exact mul_left_cancel₀ hpos.ne' (hs.trans ht'.symm)

theorem score_square_to_coordinate {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (product d).map (fun g => (sphereScore g i)^2 / (d:ℝ)) = squareLaw i := by
  have hm : Measurable (fun g : Fin d → ℝ => direction (WithLp.toLp 2 g)) := by
    unfold direction; fun_prop
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [squareLaw, ← sampled_direction_law, Measure.map_map (by fun_prop) hm]
  congr 1
  funext g
  simp [Function.comp_apply,score_as_direction,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d), hn]

end PCABetaScore
end

end OMA.S_mo_122963

open OMA.S_mo_122963.PCARate OMA.S_mo_122963.PCAGeometry OMA.S_mo_122963.PCAScores in
theorem OMA.solution : type_of% @OMA.S_mo_122963.main := by
  exact ⟨fun _ _ hn => raw_centered_columns hn,
    fun _ _ _ M load hm U => gaussian_joint_rotation M load hm U,
    fun _ _ hn X v l hl i he hv => standardized_score hn X v l hl i he hv,
    fun _ _ _ hn M load hm i j h => centered_pca_score_law hn M load hm i j h,
    fun _ hd i => ⟨coordinate_law i, rms_coupling hd i,
      OMA.S_mo_122963.SphericalMoments.actual_score_moments hd i⟩,
    fun _ hd i => (OMA.S_mo_122963.PCABetaScore.score_square_to_coordinate (by omega) i).trans
      (OMA.S_mo_122963.PCABetaScore.square_beta_of_recurrence hd i
        (OMA.S_mo_122963.SphericalRecurrence.coordinate_recurrence (by omega) i)),
    gaussianMoments,
    paired, sparse_kurt, balanced_kurt⟩

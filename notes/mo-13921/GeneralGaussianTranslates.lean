import Mathlib

/-!
# Lower bounds for signed Gaussian translates

Source: gondolier, https://mathoverflow.net/questions/13921 (CC BY-SA 2.5).
The trigonometric moment matrix method is due to Yun Ma, Yihong Wu and
Pengkun Yang, Proposition 2, https://arxiv.org/abs/2404.08913.
Formalization: @thomasharvey94.

The target is the density of the sum of two independent standard Gaussian
variables. Every real linear combination of m translated standard Gaussian
densities has the stated positive lower bound for its L¹ approximation error.
-/

section
namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal

noncomputable def phase (t x : ℝ) : ℂ := Complex.exp ((t:ℂ)*x*Complex.I)
noncomputable def moment (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ x, f x • phase t x
noncomputable def densityError {m:ℕ} (a x : Fin m → ℝ) (y:ℝ) : ℝ :=
  gaussianPDFReal 0 2 y-∑ i, a i*gaussianPDFReal (x i) 1 y
noncomputable def errorL1 {m:ℕ} (a x : Fin m → ℝ) : ℝ := ∫ y, |densityError a x y|

@[simp] theorem norm_phase (t x:ℝ) : ‖phase t x‖=1 := by simp [phase,Complex.norm_exp]
theorem continuous_phase (t:ℝ) : Continuous (phase t) := by unfold phase;fun_prop
theorem integrable_test {f:ℝ→ℝ} (hf:Integrable f) (t:ℝ) : Integrable (fun x => f x • phase t x) := by
  apply hf.abs.mono' (hf.aestronglyMeasurable.smul (continuous_phase t).aestronglyMeasurable)
  filter_upwards with x
  change ‖f x • phase t x‖ ≤ |f x|
  rw [norm_smul,norm_phase,mul_one]
  exact le_rfl

theorem integrable_error {m:ℕ} (a x : Fin m → ℝ) : Integrable (densityError a x) :=
  (integrable_gaussianPDFReal _ _).sub (integrable_finsetSum _ (fun i _ => (integrable_gaussianPDFReal _ _).const_mul (a i)))

theorem moment_gaussian (μ:ℝ) (v:ℝ≥0) (hv:v≠0) (t:ℝ) :
    moment (gaussianPDFReal μ v) t = (Real.exp (-(v:ℝ)*t^2/2):ℝ)*phase t μ := by
  have H := charFun_gaussianReal (μ:=μ) (v:=v) t
  rw [charFun_apply_real,integral_gaussianReal_eq_integral_smul hv] at H
  change (∫ x:ℝ, gaussianPDFReal μ v x • Complex.exp ((t:ℂ)*x*I))=_
  rw [H,phase,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem moment_error {m:ℕ} (a x : Fin m → ℝ) (t:ℝ) :
    moment (densityError a x) t=moment (gaussianPDFReal 0 2) t-∑ i, (a i:ℂ)*moment (gaussianPDFReal (x i) 1) t := by
  have htest (i:Fin m) := (integrable_test (integrable_gaussianPDFReal (x i) 1) t).const_mul (a i:ℂ)
  have hzero := integrable_test (integrable_gaussianPDFReal 0 2) t
  simp only [Complex.real_smul] at hzero htest
  unfold moment densityError
  simp_rw [sub_smul,Finset.sum_smul,mul_smul,Complex.real_smul]
  rw [integral_sub hzero (integrable_finsetSum Finset.univ (fun i _ => htest i)),
    integral_finsetSum Finset.univ (fun i _ => htest i)]
  simp_rw [integral_const_mul]

theorem moment_error_bound {m:ℕ} (a x : Fin m → ℝ) (t:ℝ) :
    ‖(Real.exp (-t^2/2):ℝ)-∑ i, (a i:ℂ)*phase t (x i)‖ ≤ Real.exp (t^2/2)*errorL1 a x := by
  have hmod : ‖moment (densityError a x) t‖≤errorL1 a x := by
    apply (norm_integral_le_integral_norm _).trans
    simp [errorL1]
  let d := Real.exp (-t^2/2)
  have factor : moment (densityError a x) t=(d:ℂ)*((d:ℂ)-∑ i,(a i:ℂ)*phase t (x i)) := by
    rw [moment_error]
    rw [moment_gaussian 0 2 (by norm_num)]
    simp_rw [fun z => moment_gaussian z 1 (by norm_num) t]
    have he : Real.exp (-(2:ℝ)*t^2/2)=d*d := by dsimp [d];rw [←Real.exp_add];congr 1;ring
    simp only [NNReal.coe_ofNat,NNReal.coe_one,neg_mul,one_mul,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one] at *
    dsimp [d] at *
    rw [he,Complex.ofReal_mul,mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hmod
  calc _ = Real.exp (t^2/2)*(d*‖(d:ℂ)-∑ i,(a i:ℂ)*phase t (x i)‖) := by
           rw [←mul_assoc,show Real.exp (t^2/2)*d=1 by dsimp [d];rw [←Real.exp_add,show t^2/2 + -t^2/2=0 by ring,Real.exp_zero]];simp [d]
       _ ≤ _ := mul_le_mul_of_nonneg_left hmod (Real.exp_pos _).le

end GaussianTranslate
end

section
namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex Matrix Set
open scoped BigOperators Interval ComplexConjugate

noncomputable def freq {n:ℕ} (s:ℝ) (i j : Fin n) : ℝ := ((i:ℝ)-(j:ℝ))*s
noncomputable def wave {n:ℕ} (s:ℝ) (c:Fin n→ℂ) (x:ℝ) : ℂ :=
  ∑ i, c i*phase ((i:ℝ)*s) x
noncomputable def power {n:ℕ} (s:ℝ) (c:Fin n→ℂ) (x:ℝ) : ℝ := ‖wave s c x‖^2
noncomputable def kernelSum {n:ℕ} (c:Fin n→ℂ) (M:Fin n→Fin n→ℂ) : ℂ :=
  ∑ i, ∑ j, (c i*conj (c j))*M i j

theorem phase_mul_conj (s t x:ℝ) : phase s x*conj (phase t x)=phase (s-t) x := by
  unfold phase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp
  ring

theorem expand_power {n:ℕ} (s:ℝ) (c:Fin n→ℂ) (x:ℝ) :
    (power s c x:ℂ)=kernelSum c (fun i j => phase (freq s i j) x) := by
  rw [power,Complex.sq_norm,←Complex.mul_conj]
  unfold wave kernelSum
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  have h := phase_mul_conj ((i:ℝ)*s) ((j:ℝ)*s) x
  rw [←sub_mul] at h
  change _=_*phase (((i:ℝ)-(j:ℝ))*s) x
  rw [←h]
  ring

theorem exists_annihilating {m:ℕ} (s:ℝ) (x:Fin m→ℝ) :
    ∃ c : Fin (m+1)→ℂ, c≠0 ∧ ∀ j,wave s c (x j)=0 := by
  let A : Matrix (Fin m) (Fin (m+1)) ℂ := fun j i => phase ((i:ℝ)*s) (x j)
  let L := A.mulVecLin
  have hn : ¬Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp at h
  rw [←LinearMap.ker_eq_bot] at hn
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨c,hne,fun j => ?_⟩
  have hj := congrFun (LinearMap.mem_ker.mp hc) j
  change (∑ i : Fin (m+1),phase ((i:ℝ)*s) (x j)*c i)=0 at hj
  simpa only [wave,mul_comm] using hj

theorem square_sum_bound {n:ℕ} (c:Fin n→ℂ) :
    (∑ i, ‖c i‖)^2≤(n:ℝ)*∑ i, ‖c i‖^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ (fun _:Fin n=>(1:ℝ)) (fun i => ‖c i‖)

theorem char_power {n:ℕ} (s:ℝ) (c:Fin n→ℂ) (μ:Measure ℝ) [IsFiniteMeasure μ] :
    ((∫ x,power s c x ∂μ : ℝ):ℂ)=kernelSum c (fun i j => charFun μ (freq s i j)) := by
  have hi (i j:Fin n) : Integrable (fun x => (c i*conj (c j))*phase (freq s i j) x) μ := by
    apply (Integrable.of_bound (continuous_phase _).aestronglyMeasurable 1 (ae_of_all _ (fun _ => (norm_phase _ _).le))).const_mul
  rw [←integral_complex_ofReal]
  simp_rw [expand_power,kernelSum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,charFun_apply_real,phase]

end GaussianTranslate
end

section
namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex Set
open scoped BigOperators Interval ComplexConjugate NNReal

theorem continuous_power {n:ℕ} (s:ℝ) (c:Fin n→ℂ) : Continuous (power s c) := by
  unfold power wave phase
  fun_prop

theorem power_bound {n:ℕ} (s:ℝ) (c:Fin n→ℂ) (x:ℝ) :
    power s c x ≤ (∑ i,‖c i‖)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  unfold wave
  exact (norm_sum_le _ _).trans (by simp)

theorem orthogonal_window {n:ℕ} {T:ℝ} (hT:0<T) (i j:Fin n) :
    (∫ x in -T..T, phase (freq (Real.pi/T) i j) x)=if i=j then ((2*T:ℝ):ℂ) else 0 := by
  by_cases hij:i=j
  · subst j
    simp [freq,phase]
    push_cast
    ring
  · rw [if_neg hij]
    let q := freq (Real.pi/T) i j
    have hne : (i:ℝ)≠(j:ℝ) := by exact_mod_cast (show (i:ℕ)≠(j:ℕ) from fun h=>hij (Fin.ext h))
    have hq : q≠0 := mul_ne_zero (sub_ne_zero.mpr hne) (div_ne_zero Real.pi_ne_zero hT.ne')
    let w := (q:ℂ)*I
    have hw : w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) Complex.I_ne_zero
    have hd : w*(T:ℂ)-w*(-T:ℝ) = ((i:ℤ)-(j:ℤ):ℤ)*(2*(Real.pi:ℂ)*I) := by
      dsimp [w,q,freq]
      push_cast
      field_simp [hT.ne']
      ring
    have he := Complex.exp_int_mul_two_pi_mul_I ((i:ℤ)-(j:ℤ))
    rw [←hd,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at he
    have eq (x:ℝ) : phase q x=Complex.exp (w*x) := by unfold phase;dsimp [w];congr 1;ring
    change (∫ x in -T..T, phase q x)=0
    simp_rw [eq]
    rw [integral_exp_mul_complex hw,he,sub_self,zero_div]

theorem period_integral {n:ℕ} {T:ℝ} (hT:0<T) (c:Fin n→ℂ) :
    (∫ x in -T..T, power (Real.pi/T) c x)=(2*T)*∑ i,‖c i‖^2 := by
  let S := Ioc (-T) T
  let μ := volume.restrict S
  have hle : -T≤T := by linarith
  have : IsFiniteMeasure μ := by dsimp [μ,S];infer_instance
  have h := char_power (Real.pi/T) c μ
  have hm (i j:Fin n) : charFun μ (freq (Real.pi/T) i j)=if i=j then ((2*T:ℝ):ℂ) else 0 := by
    rw [charFun_apply_real]
    change (∫ x in Ioc (-T) T,phase (freq (Real.pi/T) i j) x)=_
    rw [←intervalIntegral.integral_of_le hle]
    exact orthogonal_window hT i j
  simp_rw [hm] at h
  rw [intervalIntegral.integral_of_le hle]
  apply Complex.ofReal_injective
  change ((∫ x, power (Real.pi/T) c x ∂μ : ℝ):ℂ)=_
  rw [h]
  unfold kernelSum
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,Complex.mul_conj,
    Complex.sq_norm,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem gaussian_window {n:ℕ} {T:ℝ} (hT:0<T) (c:Fin n→ℂ) :
    (2*T*gaussianPDFReal 0 1 T)*∑ i,‖c i‖^2 ≤ ∫ y,power (Real.pi/T) c y ∂gaussianReal 0 1 := by
  let Q := power (Real.pi/T) c
  have hcont := continuous_power (Real.pi/T) c
  have hnn (y:ℝ) : 0≤Q y := sq_nonneg _
  have hInt : Integrable (fun y => gaussianPDFReal 0 1 y * Q y) :=
    (integrable_gaussianPDFReal 0 1).mul_bdd hcont.aestronglyMeasurable (c:=(∑ i,‖c i‖)^2)
      (ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hnn y)];exact power_bound _ _ _))
  have hle : -T≤T := by linarith
  have hlow (y:ℝ) (hy:y∈Ioc (-T) T) : gaussianPDFReal 0 1 T≤gaussianPDFReal 0 1 y := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [hy.1,hy.2,mul_nonneg (by linarith [hy.1] : 0≤T+y) (sub_nonneg.mpr hy.2)]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  change _ ≤ ∫ y,gaussianPDFReal 0 1 y*Q y
  calc
    _ = gaussianPDFReal 0 1 T*(∫ y in -T..T,Q y) := by rw [show (∫ y in -T..T,Q y)=_ from period_integral hT c];ring
    _ = ∫ y in Ioc (-T) T, gaussianPDFReal 0 1 T * Q y := by rw [intervalIntegral.integral_of_le hle,integral_const_mul]
    _ ≤ ∫ y in Ioc (-T) T,gaussianPDFReal 0 1 y*Q y := by
      apply setIntegral_mono_on _ hInt.restrict measurableSet_Ioc (fun y hy => mul_le_mul_of_nonneg_right (hlow y hy) (hnn y))
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hcont.intervalIntegrable _ _)).const_mul _
    _ ≤ ∫ y,gaussianPDFReal 0 1 y*Q y := setIntegral_le_integral hInt (ae_of_all _ (fun y=>mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hnn y)))

end GaussianTranslate
end

section
namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ComplexConjugate NNReal

theorem norm_kernelSum_le {n:ℕ} (c:Fin n→ℂ) (M:Fin n→Fin n→ℂ) (B:ℝ)
    (h:∀ i j, ‖M i j‖≤B) : ‖kernelSum c M‖ ≤ (∑ i, ‖c i‖)^2*B := by
  unfold kernelSum
  calc
    _ ≤ ∑ i, ∑ j, ‖(c i*conj (c j))*M i j‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ j, (‖c i‖*‖c j‖)*B := by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      simp only [norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (h i j) (by positivity)
    _ = _ := by simp only [pow_two,Finset.sum_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

theorem kernel_atoms {n m:ℕ} (s:ℝ) (c:Fin n→ℂ) (a x:Fin m→ℝ) :
    kernelSum c (fun i j => ∑ k, (a k:ℂ)*phase (freq s i j) (x k))=∑ k,(a k:ℂ)* ↑(power s c (x k)) := by
  simp_rw [expand_power,kernelSum,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem power_gaussian_upper {m:ℕ} {s:ℝ} (hs:0 ≤ s) (c:Fin (m+1)→ℂ) (a x:Fin m→ℝ)
    (hz:∀ k,wave s c (x k)=0) :
    (∫ y,power s c y ∂gaussianReal 0 1) ≤ (∑ i,‖c i‖)^2*(Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x) := by
  let M (i j:Fin (m+1)) := (Real.exp (-(freq s i j)^2/2):ℂ)-∑ k,(a k:ℂ)*phase (freq s i j) (x k)
  have hM (i j:Fin (m+1)) : ‖M i j‖ ≤ Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x := by
    apply (moment_error_bound a x (freq s i j)).trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => abs_nonneg _))
    apply Real.exp_le_exp.mpr
    have hi : (i:ℝ) ≤ m := by exact_mod_cast (show (i:ℕ) ≤ m from Nat.le_of_lt_succ i.isLt)
    have hj : (j:ℝ) ≤ m := by exact_mod_cast (show (j:ℕ) ≤ m from Nat.le_of_lt_succ j.isLt)
    have hdiff : |(i:ℝ)-(j:ℝ)| ≤ m := abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ (i:ℝ) from by positivity],by linarith [show (0:ℝ) ≤ (j:ℝ) from by positivity]⟩
    have hfreq : |freq s i j|≤(m:ℝ)*s := by rw [freq,abs_mul,abs_of_nonneg hs];exact mul_le_mul_of_nonneg_right hdiff hs
    exact div_le_div_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le hfreq) (le_of_abs_le hfreq)) (by norm_num)
  have hzero : kernelSum c (fun i j => ∑ k,(a k:ℂ)*phase (freq s i j) (x k))=0 := by
    rw [kernel_atoms];simp [power,hz]
  have hchar (t:ℝ) : charFun (gaussianReal 0 1) t=(Real.exp (-t^2/2):ℝ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp];congr 1;push_cast;ring
  have he : ((∫ y,power s c y ∂gaussianReal 0 1 : ℝ):ℂ)=kernelSum c M := by
    rw [char_power]
    simp_rw [hchar]
    rw [←sub_zero (kernelSum _ _),←hzero]
    simp only [kernelSum,M,mul_sub,Finset.sum_sub_distrib]
  have h := norm_kernelSum_le c M _ hM
  rw [←he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))] at h
  exact h

end GaussianTranslate
end

section
namespace GaussianTranslate
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem signed_window_bound {m:ℕ} (a x:Fin m→ℝ) {T:ℝ} (hT:0<T) :
    2*T*gaussianPDFReal 0 1 T/((m:ℝ)+1)*Real.exp (-((m:ℝ)*(Real.pi/T))^2/2) ≤ errorL1 a x := by
  let s := Real.pi/T
  obtain ⟨c,hc,hz⟩ := exists_annihilating s x
  have hsum : 0<∑ i,‖c i‖^2 := by
    obtain ⟨i,hi⟩ : ∃ i,c i≠0 := by simpa [funext_iff] using hc
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let B := Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x
  have hB : 0≤B := mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun _ => abs_nonneg _))
  have he := (gaussian_window hT c).trans <| (power_gaussian_upper (div_pos Real.pi_pos hT).le c a x hz).trans
    (mul_le_mul_of_nonneg_right (square_sum_bound c) hB)
  have hcore : 2*T*gaussianPDFReal 0 1 T ≤ ((m:ℝ)+1)*B := by
    apply le_of_mul_le_mul_right (a:=∑ i,‖c i‖^2) _ hsum
    simpa only [Nat.cast_add,Nat.cast_one,mul_right_comm] using he
  have hn : 0<(m:ℝ)+1 := by positivity
  have hdiv : 2*T*gaussianPDFReal 0 1 T/((m:ℝ)+1) ≤ B := (div_le_iff₀ hn).mpr (by simpa only [mul_comm B] using hcore)
  have hF : Real.exp (-((m:ℝ)*s)^2/2)*Real.exp (((m:ℝ)*s)^2/2)=1 := by
    rw [←Real.exp_add,show -((m:ℝ)*s)^2/2+((m:ℝ)*s)^2/2=0 by ring,Real.exp_zero]
  calc _ ≤ Real.exp (-((m:ℝ)*s)^2/2)*B := by rw [mul_comm];exact mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
       _ = _ := by dsimp [B];rw [←mul_assoc,hF,one_mul]

theorem signed_gaussian_rate {m:ℕ} (hm:0 < m) (a x:Fin m→ℝ) :
    Real.sqrt (2*(m:ℝ))/((m:ℝ)+1)*Real.exp (-Real.pi*m) ≤ errorL1 a x := by
  let T := Real.sqrt (Real.pi*m)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hT : 0<T := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hm')
  have hT2 : T^2=Real.pi*m := Real.sq_sqrt (mul_pos Real.pi_pos hm').le
  have hf : (m:ℝ)*(Real.pi/T)=T := by
    field_simp [hT.ne']
    linarith [hT2]
  have hscale : 2*T*(Real.sqrt (2*Real.pi))⁻¹=Real.sqrt (2*m) := by
    have hden:=Real.sqrt_pos.mpr (mul_pos (by norm_num : 0<(2:ℝ)) Real.pi_pos)
    have hn:=Real.sq_sqrt (show (0:ℝ)≤2*m by positivity)
    have hd:=Real.sq_sqrt (show (0:ℝ)≤2*Real.pi by positivity)
    rw [←div_eq_mul_inv,div_eq_iff hden.ne']
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,hn,hd,hT2]
    ring
  have h := signed_window_bound a x hT
  rw [hf] at h
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero] at h
  calc _ = 2*T*((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-T^2/2))/((m:ℝ)+1)*Real.exp (-T^2/2) := by
            rw [←hscale,show Real.exp (-(Real.pi)*(m:ℝ))=Real.exp (-T^2/2)*Real.exp (-T^2/2) by rw [←Real.exp_add];congr 1;linarith [hT2]]
            ring
       _ ≤ _ := h

theorem empty_error (a x:Fin 0→ℝ) : errorL1 a x=1 := by
  simp only [errorL1,densityError,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact integral_gaussianPDFReal_eq_one _ (by norm_num)

end GaussianTranslate
end

#print axioms GaussianTranslate.signed_window_bound
#print axioms GaussianTranslate.signed_gaussian_rate
#print axioms GaussianTranslate.empty_error

section

namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex Set
open scoped BigOperators NNReal ENNReal MeasureTheory

noncomputable def densityMeasure (f : ℝ→ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (f t))
noncomputable def signedError {m:ℕ} (f:ℝ→ℝ) (a x:Fin m→ℝ) (y:ℝ) := f y-∑ i,a i*gaussianPDFReal (x i) 1 y
noncomputable def signedL1 {m:ℕ} (f:ℝ→ℝ) (a x:Fin m→ℝ) := ∫ y,|signedError f a x y|

theorem char_density {f:ℝ→ℝ} (hf:Measurable f) (hp:∀ x,0≤f x) (t:ℝ) :
    charFun (densityMeasure f) t=moment f t := by
  rw [charFun_apply_real,densityMeasure,integral_withDensity_eq_integral_toReal_smul (μ:=volume) (f:=fun t:ℝ=>ENNReal.ofReal (f t)) (ENNReal.measurable_ofReal.comp hf) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hp _),moment,phase]

theorem mixed_moment {m:ℕ} {f:ℝ→ℝ} (hf:Integrable f) (a x:Fin m→ℝ) (t:ℝ) :
    moment (signedError f a x) t=moment f t-∑ i,(a i:ℂ)*moment (gaussianPDFReal (x i) 1) t := by
  have ht (i:Fin m) := (integrable_test (integrable_gaussianPDFReal (x i) 1) t).const_mul (a i:ℂ)
  have h0 := integrable_test hf t
  simp only [Complex.real_smul] at h0 ht
  unfold moment signedError
  simp_rw [sub_smul,Finset.sum_smul,mul_smul,Complex.real_smul]
  rw [integral_sub h0 (integrable_finsetSum Finset.univ (fun i _ => ht i)), integral_finsetSum Finset.univ (fun i _ => ht i)]
  simp_rw [integral_const_mul]

theorem mixed_error_bound {m:ℕ} (μ:Measure ℝ) [IsProbabilityMeasure μ] {f:ℝ→ℝ}
    (hf:Integrable f) (hmeas:Measurable f) (hp:∀ x,0≤f x) (hsmooth:densityMeasure f=μ ∗ gaussianReal 0 1)
    (a x:Fin m→ℝ) (t:ℝ) :
    ‖charFun μ t-∑ i,(a i:ℂ)*phase t (x i)‖≤Real.exp (t^2/2)*signedL1 f a x := by
  let d := Real.exp (-t^2/2)
  have h0 : charFun (gaussianReal 0 1) t=(d:ℂ) := by
    rw [charFun_gaussianReal];dsimp [d];rw [Complex.ofReal_exp];congr 1;push_cast;ring
  have hn : moment f t=(d:ℂ)*charFun μ t := by
    rw [←char_density hmeas hp,hsmooth,charFun_conv,h0,mul_comm]
  have he : moment (signedError f a x) t=(d:ℂ)*(charFun μ t-∑ i,(a i:ℂ)*phase t (x i)) := by
    rw [mixed_moment hf,hn]
    simp_rw [fun z=>moment_gaussian z 1 (by norm_num) t]
    simp only [NNReal.coe_one,neg_mul,one_mul,mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d];ring
  have hb := norm_integral_le_integral_norm (μ:=volume) (fun y=>signedError f a x y • phase t y)
  change ‖moment (signedError f a x) t‖≤_ at hb
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hb
  simp only [norm_smul,norm_phase,mul_one,Real.norm_eq_abs] at hb
  change d*‖charFun μ t-∑ i,(a i:ℂ)*phase t (x i)‖ ≤ signedL1 f a x at hb
  calc _ = Real.exp (t^2/2)*(d*‖charFun μ t-∑ i,(a i:ℂ)*phase t (x i)‖) := by
           rw [←mul_assoc,show Real.exp (t^2/2)*d=1 by dsimp [d];rw [←Real.exp_add,show t^2/2 + -t^2/2=0 by ring,Real.exp_zero],one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem mixed_power_upper {m:ℕ} {s:ℝ} (hs:0 ≤ s) (c:Fin (m+1)→ℂ) (a x:Fin m→ℝ)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] {E:ℝ} (hE:0≤E)
    (hFourier:∀ t:ℝ, ‖charFun μ t-∑ i,(a i:ℂ)*phase t (x i)‖≤Real.exp (t^2/2)*E)
    (hz:∀ k,wave s c (x k)=0) :
    (∫ y,power s c y ∂μ) ≤ (∑ i,‖c i‖)^2*(Real.exp (((m:ℝ)*s)^2/2)*E) := by
  let M (i j:Fin (m+1)) := charFun μ (freq s i j)-∑ k,(a k:ℂ)*phase (freq s i j) (x k)
  have hM (i j:Fin (m+1)) : ‖M i j‖ ≤ Real.exp (((m:ℝ)*s)^2/2)*E := by
    apply (hFourier (freq s i j)).trans
    apply mul_le_mul_of_nonneg_right _ hE
    apply Real.exp_le_exp.mpr
    have hi : (i:ℝ) ≤ m := by exact_mod_cast (show (i:ℕ) ≤ m from Nat.le_of_lt_succ i.isLt)
    have hj : (j:ℝ) ≤ m := by exact_mod_cast (show (j:ℕ) ≤ m from Nat.le_of_lt_succ j.isLt)
    have hdiff : |(i:ℝ)-(j:ℝ)| ≤ m := abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ (i:ℝ) from by positivity],by linarith [show (0:ℝ) ≤ (j:ℝ) from by positivity]⟩
    have hfreq : |freq s i j|≤(m:ℝ)*s := by rw [freq,abs_mul,abs_of_nonneg hs];exact mul_le_mul_of_nonneg_right hdiff hs
    exact div_le_div_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le hfreq) (le_of_abs_le hfreq)) (by norm_num)
  have hzero : kernelSum c (fun i j => ∑ k,(a k:ℂ)*phase (freq s i j) (x k))=0 := by
    rw [kernel_atoms];simp [power,hz]
  have he : ((∫ y,power s c y ∂μ : ℝ):ℂ)=kernelSum c M := by
    rw [char_power]
    rw [←sub_zero (kernelSum _ _),←hzero]
    simp only [kernelSum,M,mul_sub,Finset.sum_sub_distrib]
  have h := norm_kernelSum_le c M _ hM
  rw [←he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))] at h
  exact h

end GaussianTranslate
end

section

namespace GaussianTranslate
open MeasureTheory ProbabilityTheory Complex Set Filter
open scoped BigOperators NNReal ENNReal MeasureTheory Interval Topology

theorem phase_shift (t y u:ℝ) : phase t (y+u)=phase t u*phase t y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shifted_period {n:ℕ} {T:ℝ} (hT:0<T) (u:ℝ) (c:Fin n→ℂ) :
    (∫ y in (-T+u)..(T+u),power (Real.pi/T) c y)=(2*T)*∑ i,‖c i‖^2 := by
  let s:=Real.pi/T
  let d (i:Fin n):=c i*phase ((i:ℝ)*s) u
  have hshift (y:ℝ) : power s c (y+u)=power s d y := by
    simp only [power,wave,phase_shift,d,mul_assoc]
  rw [←intervalIntegral.integral_comp_add_right]
  change (∫ y in -T..T,power s c (y+u))=_
  simp_rw [hshift]
  rw [period_integral hT d]
  simp [d]

theorem mixed_window_lower {n:ℕ} {T:ℝ} (hT:0<T) (u b:ℝ) (g:ℝ→ℝ)
    (hg:Integrable g) (hgm:Measurable g) (hgp:∀ y,0≤g y)
    (hlow:∀ᵐ y ∂volume.restrict (Ioc (-T+u) (T+u)), b≤g y) (c:Fin n→ℂ) :
    (2*T*b)*∑ i,‖c i‖^2 ≤ ∫ y,power (Real.pi/T) c y ∂densityMeasure g := by
  let Q:=power (Real.pi/T) c
  have hcont:=continuous_power (Real.pi/T) c
  have hnn (y:ℝ):0≤Q y := sq_nonneg _
  have hInt : Integrable (fun y=>g y*Q y) := hg.mul_bdd hcont.aestronglyMeasurable
    (c:=(∑ i,‖c i‖)^2) (ae_of_all _ (fun y=> by rw [Real.norm_eq_abs,abs_of_nonneg (hnn y)];exact power_bound _ _ _))
  have hle : -T+u≤T+u := by linarith
  rw [densityMeasure,integral_withDensity_eq_integral_toReal_smul (μ:=volume) (f:=fun t:ℝ=>ENNReal.ofReal (g t)) (ENNReal.measurable_ofReal.comp hgm) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hgp _),smul_eq_mul]
  change _ ≤ ∫ y,g y*Q y
  calc
    _=b*(∫ y in (-T+u)..(T+u),Q y) := by rw [show (∫ y in (-T+u)..(T+u),Q y)=_ from shifted_period hT u c];ring
    _=∫ y in Ioc (-T+u) (T+u),b*Q y := by rw [intervalIntegral.integral_of_le hle,integral_const_mul]
    _≤∫ y in Ioc (-T+u) (T+u),g y*Q y := by
      apply integral_mono_ae _ hInt.restrict (hlow.mono (fun y hy=>mul_le_mul_of_nonneg_right hy (hnn y)))
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hcont.intervalIntegrable _ _)).const_mul _
    _≤∫ y,g y*Q y := setIntegral_le_integral hInt (ae_of_all _ (fun y=>mul_nonneg (hgp y) (hnn y)))

theorem mixed_signed_bound {m:ℕ} {f g:ℝ→ℝ} (hg:Integrable g) (hgm:Measurable g)
    (hgp:∀ y,0≤g y) [IsProbabilityMeasure (densityMeasure g)] (hf:Integrable f) (hfm:Measurable f)
    (hfp:∀ y,0≤f y) (hconv:densityMeasure f=densityMeasure g ∗ gaussianReal 0 1)
    (a x:Fin m→ℝ) {T:ℝ} (hT:0<T) (u b:ℝ) (hlow:∀ᵐ y ∂volume.restrict (Ioc (-T+u) (T+u)), b≤g y) :
    2*T*b/((m:ℝ)+1)*Real.exp (-((m:ℝ)*(Real.pi/T))^2/2) ≤ signedL1 f a x := by
  let s:=Real.pi/T
  obtain ⟨c,hc,hz⟩:=exists_annihilating s x
  have hsum : 0<∑ i,‖c i‖^2 := by
    obtain ⟨i,hi⟩ : ∃ i,c i≠0 := by simpa [funext_iff] using hc
    exact Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let B:=Real.exp (((m:ℝ)*s)^2/2)*signedL1 f a x
  have hE : 0 ≤ signedL1 f a x := integral_nonneg (fun _=>abs_nonneg _)
  have hB : 0≤B := mul_nonneg (Real.exp_pos _).le hE
  have he := (mixed_window_lower hT u b g hg hgm hgp hlow c).trans <|
    (mixed_power_upper (div_pos Real.pi_pos hT).le c a x (densityMeasure g) hE
      (mixed_error_bound (densityMeasure g) hf hfm hfp hconv a x) hz).trans
      (mul_le_mul_of_nonneg_right (square_sum_bound c) hB)
  have hcore : 2*T*b≤((m:ℝ)+1)*B := by
    apply le_of_mul_le_mul_right (a:=∑ i,‖c i‖^2) _ hsum
    simpa only [Nat.cast_add,Nat.cast_one,mul_right_comm] using he
  have hdiv : 2*T*b/((m:ℝ)+1)≤B := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm B] using hcore)
  have hexp : Real.exp (-((m:ℝ)*s)^2/2)*Real.exp (((m:ℝ)*s)^2/2)=1 := by
    rw [←Real.exp_add,show -((m:ℝ)*s)^2/2+((m:ℝ)*s)^2/2=0 by ring,Real.exp_zero]
  calc _≤Real.exp (-((m:ℝ)*s)^2/2)*B := by rw [mul_comm];exact mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
       _=_ := by dsimp [B];rw [←mul_assoc,hexp,one_mul]

/-- A single interval and density lower bound work simultaneously for all numbers of atoms. -/
theorem continuous_mixing_bound {f g:ℝ→ℝ} (hg:Integrable g) (hgc:Continuous g)
    (hgp:∀ y,0≤g y) [IsProbabilityMeasure (densityMeasure g)] (hf:Integrable f)
    (hfm:Measurable f) (hfp:∀ y,0≤f y) (hconv:densityMeasure f=densityMeasure g ∗ gaussianReal 0 1) :
    ∃ T b:ℝ, 0<T ∧ 0<b ∧ ∀ (m:ℕ) (a x:Fin m→ℝ),
      2*T*b/((m:ℝ)+1)*Real.exp (-((m:ℝ)*(Real.pi/T))^2/2) ≤ signedL1 f a x := by
  obtain ⟨u,hu⟩ : ∃ u,0<g u := by
    by_contra! hn
    have hzero : g=fun _=>0 := funext (fun y=>(hn y).antisymm (hgp y))
    have he := measure_univ (μ:=densityMeasure g)
    simp [densityMeasure,hzero] at he
  have hev : ∀ᶠ y in 𝓝 u, g u/2<g y := hgc.continuousAt (Ioi_mem_nhds (show g u/2<g u by linarith))
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε/2,g u/2,by linarith,by linarith,fun m a x=>mixed_signed_bound hg hgc.measurable hgp hf hfm hfp hconv a x (by linarith) u _ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  apply le_of_lt (hball ?_)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

#print axioms mixed_signed_bound
#print axioms continuous_mixing_bound

noncomputable def bestError (f:ℝ→ℝ) (m:ℕ) : ℝ :=
  sInf (Set.range (fun p:(Fin m→ℝ)×(Fin m→ℝ) => signedL1 f p.1 p.2))

theorem lower_bestError {f:ℝ→ℝ} {m:ℕ} {r:ℝ} (hr:∀ a x:Fin m→ℝ, r ≤ signedL1 f a x) :
    r ≤ bestError f m := by
  apply le_csInf (Set.range_nonempty _)
  rintro y ⟨⟨a,x⟩,rfl⟩
  exact hr a x

theorem positive_best_error {f g:ℝ→ℝ} (hg:Integrable g) (hgc:Continuous g)
    (hgp:∀ y,0≤g y) [IsProbabilityMeasure (densityMeasure g)] (hf:Integrable f)
    (hfm:Measurable f) (hfp:∀ y,0≤f y) (hconv:densityMeasure f=densityMeasure g ∗ gaussianReal 0 1)
    (m:ℕ) : 0 < bestError f m := by
  obtain ⟨T,b,hT,hb,h⟩ := continuous_mixing_bound hg hgc hgp hf hfm hfp hconv
  exact lt_of_lt_of_le (by positivity) (lower_bestError (h m))

#print axioms positive_best_error
end GaussianTranslate
end

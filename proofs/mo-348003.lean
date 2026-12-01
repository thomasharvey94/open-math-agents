import OMAStatements.S_mo_348003

/-! Exact logarithmic cumulant asymptotics for MathOverflow 348003. Contributor: @thomasharvey94. -/

section
open Complex Set Filter Metric
open scoped Topology
namespace CumulantEGF
noncomputable section

/-- The positive-index cumulants of an EGF whose value at zero is one. -/
def cumulant (G : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n (fun z=>Complex.log (G z)) 0

private theorem pole_derivative (a:ℂ) (ha:a≠0) (n:ℕ) :
    iteratedDeriv n (fun z:ℂ=>(z-a)⁻¹) 0 = -(n.factorial:ℂ)*a⁻¹^(n+1) := by
  rw [iteratedDeriv_comp_sub_const]
  change iteratedDeriv n Inv.inv ((0:ℂ)-a) = _
  rw [iteratedDeriv_eq_iterate,iter_deriv_inv,zero_sub,
    show (-1-(n:ℤ)) = -((n+1:ℕ):ℤ) by push_cast;ring,
    zpow_neg,zpow_natCast,neg_eq_neg_one_mul a,mul_pow,mul_inv_rev]
  simp only [←inv_pow,inv_neg,inv_one]
  rw [pow_succ (-1:ℂ)]
  have hn : (-1:ℂ)^n * (-1:ℂ)^n=1 := by rw [←mul_pow]; norm_num
  linear_combination -(n.factorial:ℂ)*a⁻¹^(n+1)*hn

/-- A simple, unique nearest zero forces the leading cumulant asymptotic with
an exponentially smaller error. This treats logarithms through their derivatives
without requiring a global choice of a logarithm. -/
theorem simple_nearest {G:ℂ→ℂ} (hG:Differentiable ℂ G) (G0:G 0=1) {ρ:ℝ}
    (hp:0<ρ) (hρ:G (ρ:ℂ)=0) (hsimple:deriv G (ρ:ℂ)≠0)
    (hnearest:∀ z:ℂ, ‖z‖ ≤ ρ → G z=0 → z=(ρ:ℂ)) :
    ∃ R C:ℝ, ρ<R ∧ ∀ n:ℕ,
      ‖cumulant G (n+1)/(n.factorial:ℂ) + (ρ:ℂ)⁻¹^(n+1)‖ ≤ C/R^n := by
  let H := dslope G (ρ:ℂ)
  have hH : Differentiable ℂ H := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s:=univ) (by simp)).mpr hG.differentiableOn)
  have hfac (z:ℂ) : (z-(ρ:ℂ))*H z=G z := by
    simpa [H,smul_eq_mul,hρ] using sub_smul_dslope G (ρ:ℂ) z
  have hn : closedBall (0:ℂ) ρ ⊆ {z|H z≠0} := by
    intro z hz he
    have hg : G z=0 := by rw [←hfac z,he,mul_zero]
    have ze := hnearest z (by simpa [mem_closedBall,dist_zero_right] using hz) hg
    subst z
    exact hsimple (by simpa [H,dslope_same] using he)
  have hU : IsOpen {z|H z≠0} := isOpen_ne.preimage hH.continuous
  obtain ⟨δ,hδ,hball⟩ := (isCompact_closedBall (0:ℂ) ρ).exists_cthickening_subset_open hU hn
  rw [cthickening_closedBall hδ.le hp.le] at hball
  let R := δ+ρ
  have hR : 0<R := add_pos hδ hp
  let T := fun z=>deriv H z/H z
  have hTd : ∀ z∈closedBall (0:ℂ) R,DifferentiableAt ℂ T z := by
    intro z hz
    exact (hH.deriv z).div (hH z) (hball hz)
  have hT : DiffContOnCl ℂ T (ball (0:ℂ) R) :=
    DifferentiableOn.diffContOnCl_ball (U:=closedBall (0:ℂ) R) (fun z hz=>(hTd z hz).differentiableWithinAt) Subset.rfl
  have hcomp := (isCompact_sphere (0:ℂ) R).bddAbove_image
    (f:=fun z=>‖T z‖) (fun z hz=>(hTd z (sphere_subset_closedBall hz)).continuousAt.norm.continuousWithinAt)
  obtain ⟨C,hC⟩ := hcomp
  have bound : ∀ z ∈ sphere (0:ℂ) R, ‖T z‖ ≤ C := fun z hz=>hC (mem_image_of_mem _ hz)
  have hρ' : (ρ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have Gdiff (z:ℂ) : deriv G z=H z+(z-(ρ:ℂ))*deriv H z := by
    have hd := ((hasDerivAt_id z).sub_const (ρ:ℂ)).mul (hH z).hasDerivAt
    change HasDerivAt (fun z:ℂ=>(z-(ρ:ℂ))*H z) _ z at hd
    rw [show (fun z:ℂ=>(z-(ρ:ℂ))*H z)=G from funext hfac] at hd
    simpa using hd.deriv
  have U0 : H 0≠0 := hn (mem_closedBall_self hp.le)
  have hgerm : deriv (fun z=>Complex.log (G z)) =ᶠ[𝓝 (0:ℂ)] (fun z=>(z-(ρ:ℂ))⁻¹ + T z) := by
    filter_upwards [hG.continuous.continuousAt (Complex.isOpen_slitPlane.mem_nhds (by simpa [G0] using Complex.one_mem_slitPlane : G 0 ∈ Complex.slitPlane)),
      hU.mem_nhds U0, (isOpen_ne (x:=(ρ:ℂ))).mem_nhds hρ'.symm] with z hgz hhz hza
    rw [((hG z).hasDerivAt.clog hgz).deriv,Gdiff,←hfac z]
    dsimp [T]
    have nz : z-(ρ:ℂ)≠0 := sub_ne_zero.mpr hza
    field_simp [nz,hhz] <;> ring
  have pole : AnalyticAt ℂ (fun z:ℂ=>(z-(ρ:ℂ))⁻¹) 0 := by fun_prop (disch:=simp [hρ'])
  have Ta : AnalyticAt ℂ T 0 := ((hH.analyticAt 0).deriv).div (hH.analyticAt 0) U0
  refine ⟨R,C,by dsimp [R];linarith,?_⟩
  intro n
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hT bound
  have hn' : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have he : cumulant G (n+1)/(n.factorial:ℂ)+(ρ:ℂ)⁻¹^(n+1)=iteratedDeriv n T 0/(n.factorial:ℂ) := by
    rw [cumulant,iteratedDeriv_succ',hgerm.iteratedDeriv_eq]
    change iteratedDeriv n ((fun z:ℂ=>(z-(ρ:ℂ))⁻¹)+T) 0 / _ + _ = _
    rw [iteratedDeriv_add pole.contDiffAt Ta.contDiffAt,pole_derivative _ hρ']
    field_simp <;> ring
  rw [he,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))).mpr
  linarith only [show ‖iteratedDeriv n T 0‖ ≤ C/R^n*(n.factorial:ℝ) by
    convert hb using 1 <;> ring]

end
end CumulantEGF
end

section
open Complex Set Filter Metric
open scoped Topology
namespace CumulantEGF
noncomputable section

def term (a:ℕ→ℝ) (n:ℕ) (z:ℂ) : ℂ := (a n:ℂ)*z^n/(n.factorial:ℂ)
def egf (a:ℕ→ℝ) (z:ℂ) : ℂ := ∑' n,term a n z

private lemma term_bound {a:ℕ→ℝ} {K R:ℝ} (hb:∀ n,|a n| ≤ K^n)
    (n:ℕ) {z:ℂ} (h:‖z‖ ≤ R) : ‖term a n z‖ ≤ (K*R)^n/(n.factorial:ℝ) := by
  simp only [term,norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) h n)
    (by positivity) ((abs_nonneg _).trans (hb n))) (by positivity)

theorem egf_summable {a:ℕ→ℝ} {K:ℝ} (hb:∀ n,|a n| ≤ K^n) (z:ℂ) :
    Summable (fun n=>term a n z) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (K*‖z‖))
    (fun n=>term_bound hb n le_rfl)

private theorem egf_differentiable_and_deriv {a:ℕ→ℝ} {K:ℝ} (hb:∀ n,|a n| ≤ K^n) (z:ℂ) :
    DifferentiableAt ℂ (egf a) z ∧
    HasSum (fun n=>deriv (term a n) z) (deriv (egf a) z) := by
  let R:=‖z‖+1
  have hz : z∈ball (0:ℂ) R := by simp [R,dist_zero_right]
  have h (n) : DifferentiableOn ℂ (term a n) (ball (0:ℂ) R) := by unfold term; fun_prop
  have hb' (n) (v:ℂ) (hv:v∈ball (0:ℂ) R) : ‖term a n v‖ ≤ (K*R)^n/(n.factorial:ℝ) :=
    term_bound hb n (by simpa [dist_zero_right] using (mem_ball.mp hv).le)
  have hu := Real.summable_pow_div_factorial (K*R)
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hu h isOpen_ball hb').differentiableAt
    (isOpen_ball.mem_nhds hz),Complex.hasSum_deriv_of_summable_norm hu h isOpen_ball hb' hz⟩

private lemma real_term (a:ℕ→ℝ) (n:ℕ) (x:ℝ) :
    term a n (x:ℂ) = ((a n*x^n/(n.factorial:ℝ):ℝ):ℂ) := by simp [term]
private lemma real_term_re (a:ℕ→ℝ) (n:ℕ) (x:ℝ) :
    (term a n (x:ℂ)).re = a n*x^n/(n.factorial:ℝ) := by rw [real_term];rfl

private lemma real_egf (a:ℕ→ℝ) (x:ℝ) :
    egf a (x:ℂ)=((∑' n,a n*x^n/(n.factorial:ℝ):ℝ):ℂ) := by
  simp only [egf,real_term,Complex.ofReal_tsum]

private lemma term_deriv (a:ℕ→ℝ) (n:ℕ) (z:ℂ) :
    deriv (term a n) z = (a n:ℂ)*((n:ℂ)*z^(n-1))/(n.factorial:ℂ) := by
  exact ((((hasDerivAt_pow n z).const_mul (a n:ℂ))).div_const (n.factorial:ℂ)).deriv

/-- For a normalized positive sequence of at most exponential growth the nearest
zero of one minus its EGF is unique and simple. The recovered coefficient bound
is for the actual Taylor coefficients of its complex logarithm. -/
theorem positive_egf {a:ℕ→ℝ} {K:ℝ} (h0:a 0=0) (h1:a 1=1)
    (hn:∀ n,0 ≤ a n) (hb:∀ n,|a n| ≤ K^n) :
    ∃ ρ R C:ℝ, 0<ρ ∧ ρ ≤ 1 ∧ ρ<R ∧ egf a (ρ:ℂ)=1 ∧
      (∀ z:ℂ, ‖z‖ ≤ ρ → egf a z=1 → z=(ρ:ℂ)) ∧
      ∀ n:ℕ, ‖cumulant (fun z=>1-egf a z) (n+1)/(n.factorial:ℂ)
               + (ρ:ℂ)⁻¹^(n+1)‖ ≤ C/R^n := by
  let A:=egf a
  have hA : Differentiable ℂ A := fun z=>(egf_differentiable_and_deriv hb z).1
  have hsum (z:ℂ) := egf_summable hb z
  have atzero : A 0=0 := by
    unfold A egf
    have hh (n:ℕ) : term a n 0=0 := by cases n <;> simp [term,h0]
    simp only [hh,tsum_zero]
  let f:=fun x:ℝ=>(A (x:ℂ)).re
  have hF : Continuous f := Complex.continuous_re.comp (hA.continuous.comp Complex.continuous_ofReal)
  have rsum (x:ℝ) : HasSum (fun n=>(term a n (x:ℂ)).re) (f x) := Complex.hasSum_re (hsum _).hasSum
  have fzero : f 0=0 := by simp [f,atzero]
  have fone : 1 ≤ f 1 := by
    have H:=(rsum 1).summable.le_tsum (1:ℕ) (fun n _=>by rw [real_term_re]; positivity [hn n])
    rw [(rsum 1).tsum_eq,real_term_re,h1] at H
    simpa using H
  obtain ⟨ρ,hx,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hF.continuousOn
    (show (1:ℝ)∈Icc (f 0) (f 1) from ⟨by linarith,fone⟩)
  have hρ : 0<ρ := lt_of_le_of_ne hx.1 (fun hr=>by subst ρ;linarith)
  have hAr : A (ρ:ℂ)=1 := by
    have hh:=real_egf a ρ
    change A (ρ:ℂ)=_ at hh
    apply Complex.ext
    · exact he
    · rw [hh];simp
  have unique (z:ℂ) (hz:‖z‖ ≤ ρ) (heq:A z=1) : z=(ρ:ℂ) := by
    by_contra hne
    have low : z.re<ρ := lt_of_le_of_ne ((re_le_norm _).trans hz) (by
      intro h
      have e:=Complex.sq_norm z
      rw [Complex.normSq_apply,h] at e
      have ii : z.im=0 := by nlinarith [sq_nonneg z.im,mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hρ.le (norm_nonneg z))]
      exact hne (Complex.ext h (by simpa using ii)))
    have le (n) : (term a n z).re ≤ (term a n (ρ:ℂ)).re := by
      apply (Complex.re_le_norm _).trans
      rw [real_term_re]
      simp only [term,norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n)]
      gcongr <;> exact hn n
    have lt : (term a 1 z).re < (term a 1 (ρ:ℂ)).re := by simpa [term,h1] using low
    have hs := (Complex.hasSum_re (hsum z).hasSum)
    have H := hs.summable.tsum_lt_tsum le lt (rsum ρ).summable
    rw [hs.tsum_eq,(rsum ρ).tsum_eq,he] at H
    change (A z).re < 1 at H
    rw [heq,Complex.one_re] at H
    exact H.false
  have hDA : deriv A (ρ:ℂ)≠0 := by
    have hs:=Complex.hasSum_re (egf_differentiable_and_deriv hb (ρ:ℂ)).2
    have nonneg (n) : 0 ≤ (deriv (term a n) (ρ:ℂ)).re := by
      rw [term_deriv,show (a n:ℂ)*((n:ℂ)*(ρ:ℂ)^(n-1))/(n.factorial:ℂ) =
        ((a n*((n:ℝ)*ρ^(n-1))/(n.factorial:ℝ):ℝ):ℂ) by push_cast;rfl]
      simp only [ofReal_re];positivity [hn n]
    have hplus := hs.summable.tsum_pos nonneg (1:ℕ) (by simp [term_deriv,h1])
    rw [hs.tsum_eq] at hplus
    intro h; change deriv (egf a) _=0 at h;simpa [h] using hplus
  let G:=fun z=>1-A z
  have hd : Differentiable ℂ G := fun z=>(hA z).const_sub _
  have hGd : deriv G (ρ:ℂ)≠0 := by
    have hh:=((hA (ρ:ℂ)).hasDerivAt.const_sub (1:ℂ)).deriv
    change deriv G _ = _ at hh
    rw [hh];exact neg_ne_zero.mpr hDA
  obtain ⟨R,C,hR,hB⟩ := simple_nearest hd (by simp [G,atzero]) hρ (by simp [G,hAr]) hGd
    (fun z hz hh=>unique z hz (eq_of_sub_eq_zero (by simpa [G] using hh)).symm)
  exact ⟨ρ,R,C,hρ,hx.2,hR,hAr,unique,hB⟩

end
end CumulantEGF
end

section
open Finset PowerSeries Complex
namespace CumulantEGF
noncomputable section

/-- Positive-index coefficients of (1+x−sqrt(1−14x+x²))/8, shifted down by one. -/
def tail : ℕ→ℝ
  | 0 => 1
  | n+1 => 4*(∑ j:Fin (n+1),tail j.val*tail (n-j.val))-tail n

def moments : ℕ→ℝ
  | 0 => 0
  | n+1 => tail n

theorem tail_bounds (n:ℕ) : 0 ≤ tail n ∧ tail n ≤ 4^n*(catalan n:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [tail]
    | succ n =>
      have hj (j:Fin (n+1)) := ih j.val j.isLt
      have hk (j:Fin (n+1)) := ih (n-j.val) (by omega)
      have h0 : tail n ≤ ∑ j:Fin (n+1),tail j.val*tail (n-j.val) := by
        have hh := Finset.single_le_sum (f:=fun j:Fin (n+1)=>tail j.val*tail (n-j.val))
          (fun j _=>mul_nonneg (hj j).1 (hk j).1) (mem_univ (0:Fin (n+1)))
        simpa [show tail 0=1 from by rw [tail]] using hh
      have bnd : (∑ j:Fin (n+1),tail j.val*tail (n-j.val)) ≤ 4^n*(catalan (n+1):ℝ) := by
        rw [catalan_succ,Nat.cast_sum,mul_sum]
        apply sum_le_sum
        intro j _
        have hh:=mul_le_mul (hj j).2 (hk j).2 (hk j).1 ((hj j).1.trans (hj j).2)
        push_cast
        convert hh using 1
        have e : (4:ℝ)^n=4^j.val*4^(n-j.val) := by rw [←pow_add];congr 1;omega
        rw [e];ring
      rw [tail]
      constructor
      · linarith [(ih n (by omega)).1]
      · rw [pow_succ]
        linarith [(ih n (by omega)).1]

theorem moment_bound (n:ℕ) : 0 ≤ moments n ∧ |moments n| ≤ (16:ℝ)^n := by
  cases n with
  | zero => norm_num [moments]
  | succ n =>
    have hc : catalan n ≤ 4^n := (catalan_eq_centralBinom_div n ▸ Nat.div_le_self _ _).trans
      (Nat.centralBinom_le_four_pow n)
    have hcr : (catalan n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast hc
    have hn := tail_bounds n
    change 0≤tail n ∧ |tail n|≤_
    refine ⟨hn.1,?_⟩
    rw [abs_of_nonneg hn.1]
    calc
      _ ≤ 4^n*(catalan n:ℝ) := hn.2
      _ ≤ 4^n*4^n := mul_le_mul_of_nonneg_left hcr (by positivity)
      _ = (16:ℝ)^n := by rw [←mul_pow];norm_num
      _ ≤ (16:ℝ)^(n+1) := by rw [pow_succ];nlinarith [pow_nonneg (by norm_num : 0≤(16:ℝ)) n]

def tailSeries : PowerSeries ℝ := PowerSeries.mk tail
def magnitudeSeries : PowerSeries ℝ := PowerSeries.X*tailSeries

theorem magnitude_coeff (n:ℕ) : coeff n magnitudeSeries=moments n := by
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply];simp [magnitudeSeries,moments]
  | succ n =>
    unfold magnitudeSeries
    rw [←pow_one (PowerSeries.X:PowerSeries ℝ),PowerSeries.coeff_X_pow_mul]
    simp [tailSeries,moments]

private theorem tailSeries_eq : tailSeries=1+PowerSeries.X*(4*tailSeries^2-tailSeries) := by
  ext n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [tailSeries,PowerSeries.constantCoeff_mk,tail]
  | succ n =>
    rw [map_add,←pow_one (PowerSeries.X:PowerSeries ℝ),PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_one, if_neg (by omega),zero_add,map_sub]
    rw [show (4:PowerSeries ℝ)=PowerSeries.C (4:ℝ) from (map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ) 4).symm]
    rw [PowerSeries.coeff_C_mul,pow_two,PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun u v=>coeff u tailSeries*coeff v tailSeries) n,Finset.sum_range]
    simp only [tailSeries,PowerSeries.coeff_mk]
    rw [tail]

/-- The exact chosen branch, encoded without a syntactically ambiguous square root. -/
theorem source_radicand :
    (1+PowerSeries.X-8*magnitudeSeries)^2 =
      (1:PowerSeries ℝ)-14*PowerSeries.X+PowerSeries.X^2 ∧
      constantCoeff (1+PowerSeries.X-8*magnitudeSeries)=1 := by
  constructor
  · unfold magnitudeSeries
    linear_combination (norm:=ring_nf) (-16*PowerSeries.X)*tailSeries_eq
  · simp [magnitudeSeries]

/-- The original example on its zero-constant branch: the EGF of the
negative of the sequence has a logarithm with an exponentially accurate
factorial asymptotic. -/
theorem source_cumulants :
    ∃ ρ R C:ℝ, 0<ρ ∧ ρ ≤ 1 ∧ ρ<R ∧ egf moments (ρ:ℂ)=1 ∧
      (∀ z:ℂ, ‖z‖ ≤ ρ → egf moments z=1 → z=(ρ:ℂ)) ∧
      ∀ n:ℕ, ‖cumulant (fun z=>1-egf moments z) (n+1)/(n.factorial:ℂ)
               + (ρ:ℂ)⁻¹^(n+1)‖ ≤ C/R^n :=
  positive_egf (by rfl) (by rw [moments,tail]) (fun n=>(moment_bound n).1) (fun n=>(moment_bound n).2)

end
end CumulantEGF
end

section
open Complex Set Filter PowerSeries
open scoped Topology

namespace CumulantEGF
noncomputable section

/-- The exponential error estimate yields the usual multiplicative asymptotic. -/
theorem cumulant_limit {G:ℂ→ℂ} {ρ R C:ℝ} (hρ:0<ρ) (hR:ρ<R)
    (h:∀ n:ℕ, ‖cumulant G (n+1)/(n.factorial:ℂ)+(ρ:ℂ)⁻¹^(n+1)‖ ≤ C/R^n) :
    Tendsto (fun n:ℕ=>cumulant G (n+1)/(n.factorial:ℂ)*(ρ:ℂ)^(n+1)) atTop (𝓝 (-1:ℂ)) := by
  have hR':0<R := hρ.trans hR
  have hne : (ρ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ.le hR'.le)
    ((div_lt_one hR').mpr hR)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n=>dist_nonneg)
    (g:=fun n:ℕ=>(C*ρ)*(ρ/R)^n)
  · intro n
    rw [dist_eq_norm,sub_neg_eq_add]
    have hz : cumulant G (n+1)/(n.factorial:ℂ)*(ρ:ℂ)^(n+1)+1 =
        (cumulant G (n+1)/(n.factorial:ℂ)+(ρ:ℂ)⁻¹^(n+1))*(ρ:ℂ)^(n+1) := by
      rw [add_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hne)]
    rw [hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    calc
      _ ≤ (C/R^n)*ρ^(n+1) := mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = _ := by rw [div_pow,pow_succ];ring
  · simpa using decay.const_mul (C*ρ)

/-- The normalized OGF has exactly one square-root determination with zero
constant term. This uniquely identifies the sequence used by the EGF. -/
theorem source_unique {F:PowerSeries ℝ} (h0:constantCoeff F=0)
    (h:(1+X+8*F)^2=(1:PowerSeries ℝ)-14*X+X^2) : F = -magnitudeSeries := by
  have hs := source_radicand.1
  have he : (1+X+8*F)^2 = (1+X-8*magnitudeSeries)^2 := h.trans hs.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · have hn : (8:PowerSeries ℝ)≠0 := by
      intro hz
      have hh:=congrArg (constantCoeff (R:=ℝ)) hz
      rw [map_zero,show constantCoeff (8:PowerSeries ℝ)=(8:ℝ) from map_natCast constantCoeff 8] at hh
      norm_num at hh
    apply mul_left_cancel₀ hn
    linear_combination e
  · have hc:=congrArg constantCoeff e
    norm_num [h0,magnitudeSeries] at hc

theorem source_limit :
    ∃ ρ : ℝ, 0<ρ ∧ ρ ≤ 1 ∧ egf moments (ρ:ℂ)=1 ∧
      (∀ z:ℂ, ‖z‖ ≤ ρ → egf moments z=1 → z=(ρ:ℂ)) ∧
      Tendsto (fun n:ℕ=>cumulant (fun z=>1-egf moments z) (n+1)/(n.factorial:ℂ)*(ρ:ℂ)^(n+1))
        atTop (𝓝 (-1:ℂ)) := by
  obtain ⟨ρ,R,C,hρ,h1,hR,he,hu,hb⟩ := source_cumulants
  exact ⟨ρ,hρ,h1,he,hu,cumulant_limit hρ hR hb⟩

end
end CumulantEGF
end

section
open CumulantEGF
open OMA.S_mo_348003
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  have norm : Normalized (-magnitudeSeries) := by
    constructor
    · simp [magnitudeSeries]
    · simpa [sub_eq_add_neg] using source_radicand.1
  constructor
  · exact ⟨-magnitudeSeries,norm,fun F hF=>source_unique hF.1 hF.2⟩
  intro F hF
  have hf:=source_unique hF.1 hF.2
  subst F
  have hg : G (-magnitudeSeries) = fun z=>1-egf moments z := by
    funext z
    simp only [G,egf,term,map_neg,magnitude_coeff,Complex.ofReal_neg,neg_mul,neg_div,tsum_neg,sub_eq_add_neg]
  have hc (n:ℕ) : OMA.S_mo_348003.cumulant (-magnitudeSeries) n =
      CumulantEGF.cumulant (fun z=>1-egf moments z) n := by
    unfold OMA.S_mo_348003.cumulant CumulantEGF.cumulant
    rw [hg]
  obtain ⟨ρ,R,C,hρ,h1,hR,he,hu,hb⟩:=source_cumulants
  refine ⟨ρ,R,C,hρ,h1,hR,?_,?_,?_,?_⟩
  · rw [hg]; dsimp; rw [he,sub_self]
  · intro z hz h
    apply hu z hz
    rw [hg] at h
    exact (sub_eq_zero.mp h).symm
  · intro n; rw [hc]; exact hb n
  · simpa only [hc] using cumulant_limit hρ hR hb

end
end

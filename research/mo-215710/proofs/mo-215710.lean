import OMAStatements.S_mo_215710

/-! Simultaneous finite-record Pearson bounds for Gaussian sensor channels. -/

/-! Every pair of coordinates of an arbitrary multivariate Gaussian has a
joint Gaussian law in two dimensions. Passing to each pair and counting
the distinct pairs reduces the full problem to the rank-two inequality
and the concentration estimate for rows with Gaussian marginals. -/

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.R_mo_215710_R1

theorem pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, (if i < j then 1 else 0 : ℝ)) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (n := n) (f := fun j => if _ < j then (1 : ℝ) else 0)]
    simpa [Nat.choose_succ_succ, add_comm] using congrArg (fun s : ℝ => n+s) ih

theorem select_normal {n m : ℕ} (g : Fin m → Fin n) (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.PosSemidef) :
    MeasurePreserving (fun x : Row n => WithLp.toLp 2 (fun i => x (g i)))
      (multivariateGaussian 0 R) (multivariateGaussian 0 (R.submatrix g g)) := by
  let L : Row n →L[ℝ] Row m := {
    toFun := fun x => WithLp.toLp 2 (fun i => x (g i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change MeasurePreserving L _ _
  refine ⟨L.continuous.measurable, ?_⟩
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have inner_sel (k : Fin m) : (fun u => inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis k) u) ∘ L =
        fun u => u (g k) := by ext; simp [PiLp.inner_apply]; rfl
    simp_rw [inner_sel, covariance_eval_multivariateGaussian hR,
      covarianceBilin_multivariateGaussian (hR.submatrix _)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

theorem one_pair {n T : ℕ} (rankTwo : rankTwoBound) (hT : 3 ≤ T)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef) (diag : ∀ i, R i i = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 2) (i j : Fin n) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real
      {x : Table n T | t ≤ |pearson x i j - R i j|} ≤
      ((1 - t^2 / 4) / (1 + t^2 / 4)) ^ (T - 2) := by
  let g : Fin 2 → Fin n := ![i,j]
  let S := R.submatrix g g
  let f (x : Row n) : Row 2 := WithLp.toLp 2 (fun k => x (g k))
  let F (x : Table n T) : Table 2 T := fun k => f (x k)
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)
  let Q' := Measure.pi (fun _ : Fin T => multivariateGaussian 0 S)
  have mp : MeasurePreserving f (multivariateGaussian 0 R) (multivariateGaussian 0 S) :=
    select_normal g R hR
  have mp' : MeasurePreserving F Q Q' := by
    refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
    change (Measure.pi _).map (fun x k => f (x k)) = _
    rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
    simp [Q',mp.map_eq]
  let A : Set (Table 2 T) := {x | t ≤ |pearson x 0 1 - S 0 1|}
  have meas_A : MeasurableSet A := by
    apply measurableSet_le measurable_const
    dsimp [pearson,crossSum,empiricalMean]
    fun_prop
  have pre : {x : Table n T | t ≤ |pearson x i j - R i j|} = F ⁻¹' A := by
    rfl
  have subset : A ⊆ bad S t := fun _ hx => ⟨0,1,by decide,hx⟩
  rw [pre]
  change Q.real (F ⁻¹' A) ≤ _
  rw [Measure.real,mp'.measure_preimage meas_A.nullMeasurableSet]
  change Q'.real A ≤ _
  have : IsProbabilityMeasure Q' := by dsimp [Q']; infer_instance
  exact (measureReal_mono subset (measure_ne_top Q' _)).trans
    (rankTwo 2 T hT S (hR.submatrix _) (fun k => diag (g k)) S.rank_le_width t ht ht')

def H1 : Prop := OMA.S_mo_215710.rankTwoBound

def H2 : Prop := OMA.S_mo_215710.marginalNormalBound

theorem main : H1 → H2 → type_of% @OMA.S_mo_215710.main := by
  rintro rankTwo marg
  refine ⟨?_, rankTwo, marg⟩
  intro n T hT R hR diag t ht ht'
  classical
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let E (p : Fin n × Fin n) : Set (Table n T) := {x | t ≤ |pearson x p.1 p.2-R p.1 p.2|}
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have incl : bad R t ⊆ ⋃ p ∈ pairs, E p := by
    rintro x ⟨i,j,hij,hx⟩
    exact Set.mem_iUnion.mpr ⟨(i,j),Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨by simp,hij⟩,hx⟩⟩
  have count : (pairs.card : ℝ) = n.choose 2 := by
    calc
      _ = ∑ p ∈ pairs, (1 : ℝ) := by simp
      _ = ∑ p : Fin n × Fin n, (if p.1 < p.2 then 1 else 0 : ℝ) := by rw [Finset.sum_filter]
      _ = _ := (Fintype.sum_prod_type _).trans (pair_count n)
  change Q.real (bad R t) ≤ _
  apply (measureReal_mono incl (measure_ne_top Q _)).trans ((measureReal_biUnion_finset_le pairs E).trans _)
  apply (Finset.sum_le_sum (fun p (hp : p ∈ pairs) =>
    one_pair rankTwo hT R hR diag t ht ht' p.1 p.2)).trans
  simp [count]

end OMA.R_mo_215710_R1

/-! The standardized determinant of a centered two-channel sample is one
minus its squared eccentricity. Its beta law supplies the exact sampling
tail; the second step compares general two-factor observations to it. -/

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Set

namespace OMA.R_mo_215710_R1_H1_R1

theorem beta_one_cdf {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hz' : z < 1) :
    (betaMeasure a 1).real (Iic z) = z ^ a := by
  have c : 1 / beta a 1 = a := by
    rw [beta,Real.Gamma_add_one ha.ne',Real.Gamma_one]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  rw [Measure.real,betaMeasure,withDensity_apply _ measurableSet_Iic,
    ← lintegral_add_compl _ measurableSet_Iic,
    setLIntegral_eq_zero measurableSet_Iic (fun x (hx : x ≤ 0) => betaPDF_eq_zero_of_nonpos hx),
    zero_add,compl_Iic,Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Iic]
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx =>
    betaPDF_of_pos_lt_one (α := a) (β := 1) hx.1 (hx.2.trans_lt hz'))]
  simp only [c,sub_self,Real.rpow_zero,mul_one]
  rw [← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hz,integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (ne_of_gt ha)]
    field_simp
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      mul_nonneg ha.le (Real.rpow_nonneg hx.1.le _)
  · exact Measurable.aestronglyMeasurable (by fun_prop)

def H1 : Prop :=
  ∀ T : ℕ, 3 ≤ T →
    let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
      (crossSum x 0 0 + crossSum x 1 1)^2
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map W =
      betaMeasure (((T - 2 : ℕ) : ℝ) / 2) 1

def H2 : Prop :=
  ∀ (n T : ℕ), 3 ≤ T → ∀ (R : Matrix (Fin n) (Fin n) ℝ), R.PosSemidef →
    (∀ i, R i i = 1) → R.rank ≤ 2 → ∀ t : ℝ, 0 < t → t < 2 →
    let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
      (crossSum x 0 0 + crossSum x 1 1)^2
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real (bad R t) ≤
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).real
        {x | W x ≤ ((1 - t^2 / 4) / (1 + t^2 / 4))^2}

theorem main : H1 → H2 → OMA.R_mo_215710_R1.H1 := by
  intro law dominate n T hT R hR diag hrank t ht ht'
  let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
    (crossSum x 0 0 + crossSum x 1 1)^2
  let u := (1 - t^2/4)/(1+t^2/4)
  let P := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hw : Measurable W := by dsimp [W,crossSum,empiricalMean]; fun_prop
  have hu : 0 < u := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 2+t by positivity)]
  have hu' : u < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos ht]
  have hz : u^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu') (show 0 < 1+u by positivity)]
  have htNat : 0 < T-2 := by omega
  have ha : 0 < (((T-2 : ℕ) : ℝ)/2) := by positivity
  apply (dominate n T hT R hR diag hrank t ht ht').trans
  change P.real (W ⁻¹' Iic (u^2)) ≤ _
  have hh := beta_one_cdf ha (sq_nonneg u) hz
  rw [← law T hT,Measure.real,Measure.map_apply hw measurableSet_Iic] at hh
  change P.real (W ⁻¹' Iic (u^2)) = _ at hh
  rw [hh]
  change (u^2 : ℝ) ^ (((T-2 : ℕ) : ℝ)/2) ≤ u^(T-2)
  rw [← Real.rpow_natCast_mul hu.le]
  norm_num
  rw [show (2 : ℝ)*(((T-2 : ℕ) : ℝ)/2) = ((T-2 : ℕ) : ℝ) by ring, Real.rpow_natCast]

end OMA.R_mo_215710_R1_H1_R1

/-! Exponential concentration of sample Pearson correlations. The coordinates may have any joint dependence, provided their marginal laws are Gaussian and the sample rows are independent. -/

section
open OMA.S_mo_215710 MeasureTheory
open scoped BigOperators

namespace PearsonSample

noncomputable def raw {n T : ℕ} (x : Table n T) (i j : Fin n) : ℝ :=
  (∑ k, x k i * x k j) / T

noncomputable def cov {n T : ℕ} (x : Table n T) (i j : Fin n) : ℝ :=
  raw x i j - empiricalMean x i * empiricalMean x j

theorem cross_eq {n T : ℕ} (hT : 0 < T) (x : Table n T) (i j : Fin n) :
    crossSum x i j = T * cov x i j := by
  have h : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [crossSum, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold cov raw empiricalMean
  field_simp
  ring

theorem pearson_eq {n T : ℕ} (hT : 0 < T) (x : Table n T) (i j : Fin n) :
    pearson x i j = cov x i j / Real.sqrt (cov x i i * cov x j j) := by
  have h : (0 : ℝ) < T := by exact_mod_cast hT
  simp only [pearson, cross_eq hT]
  rw [show (T : ℝ)*cov x i i*(T*cov x j j) = T^2*(cov x i i*cov x j j) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  exact mul_div_mul_left _ _ h.ne'

private theorem centered_error {r μ ν v a : ℝ} (ha : 0 < a)
    (herr : |r-v| < a) (hu : |μ| < Real.sqrt a) (hv : |ν| < Real.sqrt a) :
    |(r-μ*ν)-v| < 2*a := by
  have huv : |μ*ν| ≤ a := by
    rw [abs_mul, ← Real.mul_self_sqrt ha.le]
    exact mul_le_mul hu.le hv.le (abs_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ = |(r-v) - μ*ν| := by congr 1; ring
    _ ≤ |r-v| + |μ*ν| := abs_sub _ _
    _ < _ := by linarith

/-- If two diagonal estimates and their cross estimate are good, and the two
sample means are small, their sample Pearson correlation passes the test. -/
theorem pair_good {n T : ℕ} (hT : 0 < T) (x : Table n T) (i j : Fin n)
    {ρ a : ℝ} (hρ : |ρ| ≤ 1) (ha : 0 < a) (ha' : 2*a < 1)
    (hii : |raw x i i - 1| < a) (hjj : |raw x j j - 1| < a)
    (hij : |raw x i j - ρ| < a) (hμi : |empiricalMean x i| < Real.sqrt a)
    (hμj : |empiricalMean x j| < Real.sqrt a) :
    |pearson x i j - ρ| < 4*a/(1-2*a) := by
  let v := Real.sqrt (cov x i i * cov x j j)
  have hi := abs_lt.mp (centered_error ha hii hμi hμi)
  have hj := abs_lt.mp (centered_error ha hjj hμj hμj)
  have hij' : |cov x i j - ρ| < 2*a := centered_error ha hij hμi hμj
  change -(2*a) < cov x i i-1 ∧ cov x i i-1 < 2*a at hi
  change -(2*a) < cov x j j-1 ∧ cov x j j-1 < 2*a at hj
  have hh : 0 ≤ 1-2*a := by linarith
  have hi' : 0 ≤ cov x i i := by linarith [hi.1]
  have hj' : 0 ≤ cov x j j := by linarith [hj.1]
  have low : 1-2*a ≤ v := by
    apply (Real.le_sqrt hh (mul_nonneg hi' hj')).mpr
    rw [sq]
    exact mul_le_mul (by linarith [hi.1]) (by linarith [hj.1]) hh hi'
  have high : v ≤ 1+2*a := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    rw [sq]
    exact mul_le_mul (by linarith [hi.2]) (by linarith [hj.2]) hj' (by positivity)
  have hv : 0 < v := by linarith
  have hv' : |1-v| ≤ 2*a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |cov x i j - ρ*v| < 4*a := by
    calc
      _ = |(cov x i j-ρ)+ρ*(1-v)| := by congr 1; ring
      _ ≤ |cov x i j-ρ|+|ρ*(1-v)| := abs_add_le _ _
      _ < _ := by
        rw [abs_mul]
        nlinarith [mul_le_mul hρ hv' (abs_nonneg (1-v)) zero_le_one]
  rw [pearson_eq hT]
  change |cov x i j / v - ρ| < _
  rw [div_sub' hv.ne', abs_div, abs_of_pos hv, mul_comm v ρ]
  calc
    _ < 4*a/v := (div_lt_div_iff_of_pos_right hv).mpr hdiff
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) low

/-- Union over exactly the distinct raw second moments and all first moments.
No independence among sensors or between the events is required. -/
theorem bad_bound {n T : ℕ} (hT : 0 < T) (Q : Measure (Table n T)) [IsFiniteMeasure Q]
    (R : Matrix (Fin n) (Fin n) ℝ) (diag : ∀ i, R i i = 1) (hR : ∀ i j, |R i j| ≤ 1)
    {a : ℝ} (ha : 0 < a) (ha' : 2*a < 1) :
    Q.real (bad R (4*a/(1-2*a))) ≤
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
      Q.real {x | a ≤ |raw x p.1 p.2 - R p.1 p.2|}) +
    ∑ i : Fin n, Q.real {x | Real.sqrt a ≤ |empiricalMean x i|} := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)
  let A (p : Fin n × Fin n) : Set (Table n T) := {x | a ≤ |raw x p.1 p.2 - R p.1 p.2|}
  let B (i : Fin n) : Set (Table n T) := {x | Real.sqrt a ≤ |empiricalMean x i|}
  have hp {i j : Fin n} (h : i ≤ j) : (i,j) ∈ pairs := Finset.mem_filter.mpr ⟨by simp,h⟩
  have inc : bad R (4*a/(1-2*a)) ⊆ (⋃ p ∈ pairs, A p) ∪ ⋃ i, B i := by
    rintro x ⟨i,j,hij,hbad⟩
    by_contra hn
    have hraw (k l : Fin n) (hkl : k ≤ l) : |raw x k l-R k l| < a := by
      by_contra! h
      exact hn (.inl (Set.mem_iUnion.mpr ⟨(k,l),Set.mem_iUnion.mpr ⟨hp hkl,h⟩⟩))
    have hmean (k : Fin n) : |empiricalMean x k| < Real.sqrt a := by
      by_contra! h
      exact hn (.inr (Set.mem_iUnion.mpr ⟨k,h⟩))
    exact (not_lt_of_ge hbad) (pair_good hT x i j (hR i j) ha ha'
      (by simpa [diag] using hraw i i le_rfl) (by simpa [diag] using hraw j j le_rfl)
      (hraw i j hij.le) (hmean i) (hmean j))
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_biUnion_finset_le pairs A) (measureReal_iUnion_fintype_le B)))

end PearsonSample
end

section
open MeasureTheory ProbabilityTheory

namespace PearsonSample

private theorem exp_quad_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t^2/2)) (x*Real.exp (x^2/2)) x := by
  convert (((hasDerivAt_id x).pow 2).div_const 2).exp using 1 <;> simp <;> ring

theorem normal_fourth :
    (∫ x : ℝ, x^4 ∂(gaussianReal 0 1)) = 3 := by
  let E := fun t : ℝ => Real.exp (t^2/2)
  have hd₁ : deriv E = fun t => t * E t := funext fun t => (exp_quad_deriv t).deriv
  have hd₂ : deriv (fun t : ℝ => t * E t) = fun t => (1+t^2)*E t := by
    funext t
    convert ((hasDerivAt_id t).mul (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have hd₃ : deriv (fun t : ℝ => (1+t^2)*E t) = fun t => (3*t+t^3)*E t := by
    funext t
    convert (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2)).mul
      (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have hd₄ : deriv (fun t : ℝ => (3*t+t^3)*E t) = fun t => (3+6*t^2+t^4)*E t := by
    funext t
    convert ((((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul
      (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have eq : (∫ x : ℝ, x^4 ∂(gaussianReal 0 1)) =
      iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [eq,mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  change iteratedDeriv 4 E 0 = 3
  have h1 : iteratedDeriv 1 E = fun t => t*E t := by rw [iteratedDeriv_one, hd₁]
  have h2 : iteratedDeriv 2 E = fun t => (1+t^2)*E t := by
    rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, h1, hd₂]
  have h3 : iteratedDeriv 3 E = fun t => (3*t+t^3)*E t := by
    rw [show 3 = 2+1 by rfl, iteratedDeriv_succ, h2, hd₃]
  rw [show 4 = 3+1 by rfl, iteratedDeriv_succ, h3, hd₄]
  norm_num [E]

end PearsonSample
end

section
open OMA.S_mo_215710 MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace PearsonSample

private theorem integral_pair {E : Type*} [MeasurableSpace E] (P : Measure E)
    {f g : E → ℝ} (hfg : Integrable (fun z => f z*g z) P)
    (hff : Integrable (fun z => f z^2) P) (hgg : Integrable (fun z => g z^2) P)
    {C : ℝ} (hf : (∫ z, f z^2 ∂P) = C) (hg : (∫ z, g z^2 ∂P) = C) :
    |∫ z, f z * g z ∂P| ≤ C := by
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ z, (f z^2 + g z^2)/2 ∂P := by
      apply integral_mono hfg.abs ((hff.add hgg).div_const _)
      intro z
      change |f z*g z| ≤ (f z^2 + g z^2)/2
      rw [abs_mul]
      nlinarith [sq_nonneg (|f z|-|g z|), sq_abs (f z), sq_abs (g z)]
    _ = C := by rw [integral_div, integral_add hff hgg, hf, hg]; ring

theorem normal_row_facts {n : ℕ} (P : Measure (Row n)) [IsProbabilityMeasure P]
    (hmarg : gaussianMarginals n P) :
    (∀ i : Fin n, (∫ z, z i ∂P) = 0) ∧ (∀ i, popCorr P i i = 1) ∧
    (∀ i j, |popCorr P i j| ≤ 1) ∧ (∀ i : Fin n, MemLp (fun z : Row n => z i) 2 P) ∧
    (∀ i j : Fin n, MemLp (fun z : Row n => z i*z j) 2 P) ∧
    (∀ i j : Fin n, variance (fun z : Row n => z i*z j) P ≤ 3) ∧
    (∀ i : Fin n, variance (fun z : Row n => z i) P = 1) := by
  classical
  let G := gaussianReal 0 1
  let F (i : Fin n) (z : Row n) := z i
  have meas (i : Fin n) : Measurable (F i) := by dsimp [F]; fun_prop
  have mp (i : Fin n) : MeasurePreserving (F i) P G := ⟨meas i, hmarg i⟩
  have LL (i : Fin n) (p : ℝ≥0∞) (hp : p ≠ ⊤) : MemLp (F i) p P :=
    (memLp_id_gaussianReal' p hp).comp_measurePreserving (mp i)
  have transInt (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ z, g (F i z) ∂P) = ∫ x, g x ∂G := by
    rw [← (mp i).map_eq, integral_map (meas i).aemeasurable hg.aestronglyMeasurable]
  have zmean (i : Fin n) : (∫ z, F i z ∂P) = 0 := by
    simpa [G] using transInt i id measurable_id
  have zvar (i : Fin n) : variance (F i) P = 1 := by
    have h := variance_map (X := id) measurable_id.aemeasurable ((meas i).aemeasurable (μ := P))
    rw [(mp i).map_eq] at h
    simpa [G] using h.symm
  have zsq (i : Fin n) : (∫ z, F i z^2 ∂P) = 1 := by
    have h := variance_eq_integral ((meas i).aemeasurable (μ := P))
    simpa [zvar, zmean] using h.symm
  have z4 (i : Fin n) : (∫ z, F i z^4 ∂P) = 3 :=
    (transInt i _ (measurable_id.pow_const 4)).trans normal_fourth
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  have hp (i j : Fin n) : MemLp (fun z => F i z*F j z) 2 P :=
    (LL j 4 (by norm_num)).mul' (LL i 4 (by norm_num))
  have prodVar (i j : Fin n) : variance (fun z => F i z*F j z) P ≤ 3 := by
    apply (variance_le_expectation_sq (hp i j).aestronglyMeasurable).trans
    change (∫ z, (F i z * F j z)^2 ∂P) ≤ 3
    have hi (k : Fin n) : Integrable (fun z => (F k z^2)^2) P := by
      simpa only [sq] using (hp k k).integrable_sq
    have he (k : Fin n) : (∫ z, (F k z^2)^2 ∂P) = 3 := by
      simpa only [← pow_mul, Nat.reduceMul] using z4 k
    have h2 : Integrable (fun z => F i z^2 * F j z^2) P := by
      simpa only [mul_pow] using (hp i j).integrable_sq
    simp_rw [mul_pow]
    exact (le_abs_self _).trans (integral_pair P h2 (hi i) (hi j) (he i) (he j))
  have hr (i j : Fin n) : |popCorr P i j| ≤ 1 :=
    integral_pair P ((hp i j).integrable (by norm_num)) ((LL i 2 (by norm_num)).integrable_sq)
      ((LL j 2 (by norm_num)).integrable_sq) (zsq i) (zsq j)
  exact ⟨zmean, fun i => by simpa [popCorr, sq, F] using zsq i, hr,
    fun i => LL i 2 (by norm_num), hp, prodVar, zvar⟩

end PearsonSample
end

section
open MeasureTheory ProbabilityTheory

namespace PearsonSample

theorem normal_square_exponential :
    (∫ x : ℝ, Real.exp (3*x^2/8) ∂gaussianReal 0 1) = 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have he (x : ℝ) : (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) *
      Real.exp (3*x^2/8) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/8:ℝ)*x^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2 <;> ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian]
  have heq : Real.sqrt (Real.pi / (1/8)) = 2 * Real.sqrt (2*Real.pi) := by
    apply le_antisymm <;> apply le_of_sq_le_sq <;>
      first | positivity | (rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; linarith)
  rw [heq]
  field_simp

theorem integrable_normal_square_exponential :
    Integrable (fun x : ℝ => Real.exp (3*x^2/8)) (gaussianReal 0 1) :=
  by_contra fun h => by have hh := integral_undef h; rw [normal_square_exponential] at hh; norm_num at hh

private theorem exp_remainder (u : ℝ) : Real.exp u ≤ 1+u + u^2*Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
  have hr : |Real.exp u -(1+u)| ≤ u^2*Real.exp |u| := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  linarith [le_abs_self (Real.exp u-(1+u))]

private theorem exp_large : (9/2:ℝ) ≤ Real.exp (5/3-1/64) := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 5/3-1/64 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

/-- A pointwise envelope for a centered product with unit-variance marginals.
Its expectation under arbitrary Gaussian marginals is at most 16. -/
theorem centered_product_envelope {x y ρ s : ℝ} (hρ : |ρ| ≤ 1) (hs : |s| ≤ 1/64) :
    Real.exp (s*(x*y-ρ)) ≤ 1+s*(x*y-ρ) +
      4*s^2*(Real.exp (3*x^2/8)+Real.exp (3*y^2/8)) := by
  let z := (x^2+y^2)/2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have huv : |x*y-ρ| ≤ 1+z := by
    calc
      _ ≤ |x*y|+|ρ| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; dsimp [z]; nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hsuv : |s*(x*y-ρ)| ≤ (1+z)/64 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hs huv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/64)]
  have hlinear : 1+z ≤ 6*Real.exp ((z-5)/6) := by
    linarith [Real.add_one_le_exp ((z-5)/6)]
  have hdiv : 36 ≤ 8*Real.exp (5/3-1/64) := by linarith [exp_large]
  have hfac : 36*Real.exp (-(5/3-1/64)) ≤ 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hdiv
  have hterm : (x*y-ρ)^2*Real.exp |s*(x*y-ρ)| ≤ 8*Real.exp (3*z/8) := by
    calc
      _ ≤ (6*Real.exp ((z-5)/6))^2 * Real.exp ((1+z)/64) := by
        apply mul_le_mul _ (Real.exp_le_exp.mpr hsuv) (Real.exp_nonneg _) (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (huv.trans hlinear) 2
      _ = (36*Real.exp (-(5/3-1/64))) * Real.exp ((1/3+1/64)*z) := by
        have hl : (6*Real.exp ((z-5)/6))^2 * Real.exp ((1+z)/64) =
            36*Real.exp (2*((z-5)/6)+(1+z)/64) := by
          rw [Real.exp_add, show 2*((z-5)/6)=(z-5)/6+(z-5)/6 by ring,Real.exp_add]
          ring
        rw [hl,mul_assoc,← Real.exp_add]
        congr 2 <;> ring
      _ ≤ 8*Real.exp (3*z/8) := by
        apply mul_le_mul hfac (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by norm_num)
        nlinarith
  have avg : Real.exp (3*z/8) ≤ (Real.exp (3*x^2/8)+Real.exp (3*y^2/8))/2 := by
    have hh := convexOn_exp.2 (Set.mem_univ (3*x^2/8)) (Set.mem_univ (3*y^2/8))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at hh
    calc
      _ = Real.exp ((1/2)*(3*x^2/8)+(1/2)*(3*y^2/8)) := by congr 1; dsimp [z]; ring
      _ ≤ _ := hh
      _ = _ := by ring
  have h := exp_remainder (s*(x*y-ρ))
  rw [mul_pow, mul_assoc] at h
  nlinarith [mul_le_mul_of_nonneg_left hterm (sq_nonneg s),
    mul_le_mul_of_nonneg_left avg (show 0 ≤ 8*s^2 by positivity)]

end PearsonSample
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PearsonSample

/-- Exact finite iid two-sided Chernoff reduction to the exponential moment of
a single row statistic. No independence is assumed within a row. -/
theorem iid_row_chernoff {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (Y : E → ℝ) (hY : Measurable Y) {T : ℕ} (hT : 0 < T)
    {a s : ℝ} (hs : 0 ≤ s)
    (hpos : Integrable (fun x => Real.exp (s * Y x)) P)
    (hneg : Integrable (fun x => Real.exp (-s * Y x)) P) :
    (Measure.pi fun _ : Fin T => P).real
      {x | a ≤ |(∑ i, Y (x i)) / T|} ≤
      Real.exp (-s*(T*a)) * (mgf Y P s ^ T + mgf Y P (-s) ^ T) := by
  classical
  let Q := Measure.pi fun _ : Fin T => P
  let F (i : Fin T) (x : Fin T → E) := Y (x i)
  let S := ∑ i : Fin T, F i
  have hi : iIndepFun F Q := iIndepFun_pi (fun _ => hY.aemeasurable)
  have hm (i : Fin T) : Measurable (F i) := hY.comp (measurable_pi_apply i)
  have heval (i : Fin T) : MeasurePreserving (fun x : Fin T → E => x i) Q P :=
    measurePreserving_eval _ i
  have hmgf (u : ℝ) (i : Fin T) : mgf (F i) Q u = mgf Y P u := by
    have hh := mgf_map (Y := fun x : Fin T → E => x i) (X := Y) (t := u)
      ((heval i).measurable.aemeasurable (μ := Q))
      (hY.const_mul u).exp.aestronglyMeasurable
    rw [(heval i).map_eq] at hh
    exact hh.symm
  have htotal (u : ℝ) : mgf S Q u = mgf Y P u ^ T := by
    simpa [S, hmgf] using (hi.mgf_sum (t := u) hm Finset.univ)
  have hint (u : ℝ) (h : Integrable (fun x => Real.exp (u * Y x)) P) :
      Integrable (fun x => Real.exp (u * S x)) Q := by
    exact hi.integrable_exp_mul_sum hm (fun i _ => ((heval i).integrable_comp h.1).mpr h)
  have hup := measure_ge_le_exp_mul_mgf (μ := Q) (X := S) ((T : ℝ)*a) hs (hint s hpos)
  have hdn := measure_le_le_exp_mul_mgf (μ := Q) (X := S) (-((T : ℝ)*a))
    (neg_nonpos.mpr hs) (hint (-s) hneg)
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have inc : {x : Fin T → E | a ≤ |(∑ i, Y (x i))/T|} ⊆
      {x | T*a ≤ S x} ∪ {x | S x ≤ -(T*a)} := by
    intro x hx
    rw [Set.mem_ofPred_eq, abs_div, abs_of_pos ht, le_div_iff₀ ht, le_abs] at hx
    change T*a ≤ S x ∨ S x ≤ -(T*a)
    have heq : S x = ∑ i, Y (x i) := by simp [S,F]
    rw [heq]
    rcases hx with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  apply (measureReal_mono (μ := Q) inc).trans
  apply (measureReal_union_le _ _).trans
  rw [htotal] at hup hdn
  calc
    _ ≤ _ := add_le_add hup hdn
    _ = _ := by rw [neg_neg, mul_neg, ← neg_mul]; ring

end PearsonSample
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators

namespace PearsonSample

/-- A uniform local MGF bound for a centered product of any two coordinates
with standard Gaussian marginals. Their copula is arbitrary. -/
theorem gaussian_product_mgf {n : ℕ} (P : Measure (Row n)) [IsProbabilityMeasure P]
    (hmarg : gaussianMarginals n P) (i j : Fin n) {s : ℝ} (hs : |s| ≤ 1/64) :
    let Y := fun x : Row n => x i*x j - popCorr P i j
    Integrable (fun x => Real.exp (s * Y x)) P ∧ mgf Y P s ≤ Real.exp (16*s^2) := by
  classical
  let ρ := popCorr P i j
  let Y := fun x : Row n => x i*x j - ρ
  let g (k : Fin n) (x : Row n) := Real.exp (3*(x k)^2/8)
  let upper (x : Row n) := 1 + s * Y x + 4*s^2*(g i x + g j x)
  obtain ⟨_,_,hr,_,hp,_,_⟩ := normal_row_facts P hmarg
  have mp (k : Fin n) : MeasurePreserving (fun x : Row n => x k) P (gaussianReal 0 1) :=
    ⟨by fun_prop, hmarg k⟩
  have hg (k) : Integrable (g k) P :=
    (mp k).integrable_comp_of_integrable integrable_normal_square_exponential
  have hgint (k) : (∫ x, g k x ∂P) = 2 := by
    rw [← normal_square_exponential, ← (mp k).map_eq, integral_map (mp k).measurable.aemeasurable
      (by fun_prop)]
  have hy : Integrable Y P := ((hp i j).integrable (by norm_num)).sub (integrable_const ρ)
  have hcenter : (∫ x, Y x ∂P) = 0 := by
    rw [show (∫ x,Y x ∂P) = _ from integral_sub ((hp i j).integrable (by norm_num))
        (integrable_const ρ)]
    simp [ρ,popCorr]
  have hu : Integrable upper P := ((integrable_const 1).add (hy.const_mul s)).add
    (((hg i).add (hg j)).const_mul (4*s^2))
  have hle (x) : Real.exp (s*Y x) ≤ upper x := centered_product_envelope (hr i j) hs
  have hInt : Integrable (fun x => Real.exp (s*Y x)) P := by
    apply hu.mono' (by dsimp [Y]; fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hle x
  refine ⟨hInt, ?_⟩
  change (∫ x, Real.exp (s*Y x) ∂P) ≤ Real.exp (16*s^2)
  have hupper : (∫ x, upper x ∂P) = 1+16*s^2 := by
    dsimp only [upper]
    rw [integral_add (f := fun x => 1+s*Y x) (g := fun x => 4*s^2*(g i x+g j x))
        ((integrable_const 1).add (hy.const_mul s)) (((hg i).add (hg j)).const_mul _),
      integral_add (integrable_const 1) (hy.const_mul _), integral_const_mul, integral_const_mul,
      integral_add (hg i) (hg j), hgint, hgint, hcenter]
    simp; ring
  apply (integral_mono hInt hu hle).trans
  rw [hupper, add_comm]
  exact Real.add_one_le_exp _

private theorem power_exps {T : ℕ} {u v : ℝ} :
    Real.exp u * (Real.exp v)^T = Real.exp (u+T*v) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem gaussian_raw_tail {n T : ℕ} (hT : 0 < T) (P : Measure (Row n))
    [IsProbabilityMeasure P] (hmarg : gaussianMarginals n P) (i j : Fin n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    (Measure.pi fun _ : Fin T => P).real {x | a ≤ |raw x i j - popCorr P i j|} ≤
    2 * Real.exp (-(T : ℝ)*a^2/64) := by
  classical
  let ρ := popCorr P i j
  let Y := fun z : Row n => z i*z j - ρ
  let s := a/32
  have hs : |s| ≤ 1/64 := by dsimp [s]; rw [abs_of_pos (by positivity)]; linarith
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hp := gaussian_product_mgf P hmarg i j hs
  have hn := gaussian_product_mgf P hmarg i j (show |-s| ≤ 1/64 by simpa using hs)
  have hb := iid_row_chernoff P Y (by dsimp [Y]; fun_prop) hT (a := a) (show 0 ≤ s by
    dsimp [s]; positivity) hp.1 hn.1
  have he (x : Table n T) : (∑ k, Y (x k))/T = raw x i j - ρ := by
    simp [Y,raw,Finset.sum_sub_distrib]
    field_simp
  simp only [he] at hb
  apply hb.trans
  have hpn : mgf Y P s ^ T ≤ Real.exp (16*s^2)^T :=
    pow_le_pow_left₀ mgf_nonneg hp.2 T
  have hnn : mgf Y P (-s) ^ T ≤ Real.exp (16*s^2)^T :=
    pow_le_pow_left₀ mgf_nonneg (by simpa [neg_sq] using hn.2) T
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hpn hnn) (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(T : ℝ)*a^2/64) := by
      rw [mul_add,power_exps]
      dsimp [s]
      rw [show -(a/32)*(T*a)+T*(16*(a/32)^2) = -(T:ℝ)*a^2/64 by ring]
      ring

theorem gaussian_mean_tail {n T : ℕ} (hT : 0 < T) (P : Measure (Row n))
    [IsProbabilityMeasure P] (hmarg : gaussianMarginals n P) (i : Fin n)
    {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi fun _ : Fin T => P).real {x | b ≤ |empiricalMean x i|} ≤
    2 * Real.exp (-(T : ℝ)*b^2/2) := by
  let F := fun x : Row n => x i
  have mp : MeasurePreserving F P (gaussianReal 0 1) := ⟨by dsimp [F]; fun_prop,hmarg i⟩
  have hint (u : ℝ) : Integrable (fun x => Real.exp (u*F x)) P :=
    mp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal u)
  have hh := iid_row_chernoff P F mp.measurable hT (a := b) hb (hint _) (hint _)
  apply hh.trans
  rw [mgf_gaussianReal mp.map_eq, mgf_gaussianReal mp.map_eq]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, neg_sq, mul_add, power_exps]
  rw [show -b*(T*b)+(T:ℝ)*(b^2/2) = -(T:ℝ)*b^2/2 by ring]
  exact le_of_eq (by ring)

end PearsonSample
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators

namespace PearsonSample

private theorem triangle_card (n : ℕ) :
    ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)).card : ℝ) =
      n*(n+1)/2 := by
  classical
  let f (i j : Fin n) : ℝ := if i ≤ j then 1 else 0
  have hc : ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)).card : ℝ) =
      ∑ i, ∑ j, f i j := by
    calc
      _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2), (1 : ℝ) := by simp
      _ = ∑ p : Fin n × Fin n, f p.1 p.2 := by rw [Finset.sum_filter]
      _ = _ := Fintype.sum_prod_type _
  have pair (i j : Fin n) :
      f i j + f j i = 1 + (if i=j then (1:ℝ) else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h.le,not_le.mpr h,h.ne]
    · simp [f,h]
    · simp [f,h.le,not_le.mpr h,h.ne']
  have h : (∑ i : Fin n, ∑ j, (f i j + f j i)) = (n:ℝ)^2+n := by
    simp_rw [pair,Finset.sum_add_distrib]
    simp; ring
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => f j i)] at h
  rw [hc]
  linarith

/-- This is the full marginal-normal exponential assertion of the upstream
statement, for iid data and every joint copula with standard normal marginals. -/
theorem marginal_normal_exponential : marginalNormalBound := by
  intro n T hT P _ hmarg t ht ht'
  dsimp only
  let a := t/(2*(2+t))
  have ha : 0 < a := by dsimp [a]; positivity
  have hhalf : a < 1/2 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hsmall : 2*a < 1 := by linarith
  have hcrit : 4*a/(1-2*a) = t := by
    dsimp [a]
    field_simp
    ring
  obtain ⟨_,hd,hr,_,_,_,_⟩ := normal_row_facts P hmarg
  have hh := bad_bound (n := n) (T := T) (by omega) (Measure.pi (fun _ : Fin T => P))
    (popCorr P) hd hr ha hsmall
  rw [hcrit] at hh
  apply hh.trans
  have ht' : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hex : Real.exp (-(T : ℝ)*a^2/64) ≤ Real.exp (-(T : ℝ)*a^2/(64+8*a)) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (T:ℝ)*a^2 by positivity) ha.le]
  apply add_le_add
  · apply (Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n => p.1 ≤ p.2)) => (gaussian_raw_tail (T := T) (by omega)
        P hmarg p.1 p.2 ha hhalf.le).trans (mul_le_mul_of_nonneg_left hex zero_le_two))).trans
    simp only [Finset.sum_const,nsmul_eq_mul,triangle_card]
    dsimp [a]
    linarith
  · apply (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      gaussian_mean_tail (T := T) (by omega) P hmarg i (Real.sqrt_nonneg a))).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.sq_sqrt ha.le]
    dsimp [a]
    linarith

end PearsonSample
end

theorem PearsonComplete.marginal : OMA.R_mo_215710_R1.H2 := PearsonSample.marginal_normal_exponential

/-! Rank-two arrays inherit their correlation distortion from the same latent Gaussian plane. -/

/-! Algebraic implications used in the proof of the Pearson matrix bounds. -/

namespace PearsonBounds

private theorem normalized_mono_nonneg {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hk : 0 < k) :
    a / Real.sqrt (a^2+k) ≤ b / Real.sqrt (b^2+k) := by
  have hb : 0 ≤ b := ha.trans hab
  have ha' : 0 < a^2+k := by positivity
  have hb' : 0 < b^2+k := by positivity
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr ha') (Real.sqrt_pos.mpr hb')).mpr
  have he : (a * Real.sqrt (b^2+k))^2 ≤ (b * Real.sqrt (a^2+k))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]
    nlinarith [mul_nonneg hk.le (show 0 ≤ b^2-a^2 by nlinarith [sq_le_sq' (by linarith) hab])]
  exact le_of_sq_le_sq he (by positivity)

private theorem normalized_mono {k : ℝ} (hk : 0 < k) :
    Monotone (fun z : ℝ => z / Real.sqrt (z^2+k)) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact normalized_mono_nonneg ha hab hk
  by_cases hb : 0 ≤ b
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (Real.sqrt_nonneg _)).trans
      (div_nonneg hb (Real.sqrt_nonneg _))
  have h := normalized_mono_nonneg (neg_nonneg.mpr (le_of_not_ge hb)) (neg_le_neg hab) hk
  simpa only [neg_sq, neg_div, neg_le_neg_iff] using h

/-- The cosine of the transformed angle, written using its signed dot product
and its positive area, lies between its two principal-axis extremizers. -/
theorem gram_angle_interval {ρ e c : ℝ} (hρ : |ρ| < 1) (he : 0 ≤ e) (he1 : e < 1)
    (hc : |c| ≤ 1) :
    let k := (1-e^2)*(1-ρ^2)
    let r := (ρ+e*c)/Real.sqrt ((ρ+e*c)^2+k)
    (ρ-e)/(1-e*ρ) ≤ r ∧ r ≤ (ρ+e)/(1+e*ρ) := by
  dsimp only
  have hρ' := abs_lt.mp hρ
  have hk : 0 < (1-e^2)*(1-ρ^2) := by
    apply mul_pos <;> nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith),
      mul_pos (sub_pos.mpr hρ'.2) (show 0 < 1+ρ by linarith [hρ'.1])]
  have hprod : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ.le).trans_lt he1
  have hlo : 0 ≤ 1-e*ρ := by linarith [(abs_lt.mp hprod).2]
  have hhi : 0 ≤ 1+e*ρ := by linarith [(abs_lt.mp hprod).1]
  have hmin := normalized_mono hk (show ρ-e ≤ ρ+e*c by
    nlinarith [mul_nonneg he (show 0 ≤ 1+c by linarith [(abs_le.mp hc).1])])
  have hmax := normalized_mono hk (show ρ+e*c ≤ ρ+e by
    nlinarith [mul_nonneg he (sub_nonneg.mpr (abs_le.mp hc).2)])
  dsimp only at hmin hmax
  rw [show (ρ-e)^2 + (1-e^2)*(1-ρ^2) = (1-e*ρ)^2 by ring, Real.sqrt_sq hlo] at hmin
  rw [show (ρ+e)^2 + (1-e^2)*(1-ρ^2) = (1+e*ρ)^2 by ring, Real.sqrt_sq hhi] at hmax
  exact ⟨hmin, hmax⟩

/-- An angle-distortion interval turns into an additive correlation bound. -/
theorem distortion {r ρ e : ℝ} (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    |r-ρ| * (1-e*|ρ|) ≤ e*(1-ρ^2) := by
  have hp : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ).trans_lt he1
  have hleft : 0 < 1-e*ρ := by linarith [(abs_lt.mp hp).2]
  have hright : 0 < 1+e*ρ := by linarith [(abs_lt.mp hp).1]
  have hl := (div_le_iff₀ hleft).mp lower
  have hu := (le_div_iff₀ hright).mp upper
  by_cases hs : ρ ≤ r
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have horder : 1-e*|ρ| ≤ 1+e*ρ := by
      nlinarith [mul_nonneg he (show 0 ≤ |ρ| + ρ by linarith [neg_le_abs ρ])]
    calc
      _ ≤ (r-ρ)*(1+e*ρ) := mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr hs)
      _ ≤ _ := by nlinarith
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
    have horder : 1-e*|ρ| ≤ 1-e*ρ := by
      nlinarith [mul_nonneg he (sub_nonneg.mpr (le_abs_self ρ))]
    calc
      _ ≤ (ρ-r)*(1-e*ρ) := by
        rw [neg_sub]
        exact mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr (le_of_not_ge hs))
      _ ≤ _ := by nlinarith

/-- The uniform threshold is obtained by completing a square in |ρ|. -/
theorem necessary_eccentricity {r ρ e t : ℝ} (ht1 : t ≤ |r-ρ|)
    (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    t / (1 + t^2/4) ≤ e := by
  have hd := distortion hρ he he1 lower upper
  have hpos : 0 ≤ 1-e*|ρ| :=
    sub_nonneg.mpr ((mul_le_of_le_one_right he hρ).trans he1.le)
  have hh := (mul_le_mul_of_nonneg_right ht1 hpos).trans hd
  have hsq := sq_nonneg (|ρ| - t/2)
  rw [sub_sq, sq_abs] at hsq
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg he hsq]

/-- Pair events may be assigned to a common latent plane. Only the number of
distinct planes enters the union bound, regardless of dependence. -/
theorem simultaneous_from_planes {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (assign : ι → κ) (r : ι → Ω → ℝ) (ρ : ι → ℝ) (e : κ → Ω → ℝ)
    (t : ℝ) (B : ℝ) (hρ : ∀ i, |ρ i| ≤ 1)
    (he : ∀ k ω, 0 ≤ e k ω ∧ e k ω < 1)
    (interval : ∀ i ω, let η := e (assign i) ω
      (ρ i-η)/(1-η*ρ i) ≤ r i ω ∧ r i ω ≤ (ρ i+η)/(1+η*ρ i))
    (tail : ∀ k, μ.real {ω | t/(1+t^2/4) ≤ e k ω} ≤ B) :
    μ.real {ω | ∃ i, t ≤ |r i ω - ρ i|} ≤ Fintype.card κ * B := by
  classical
  let E : κ → Set Ω := fun k => {ω | t/(1+t^2/4) ≤ e k ω}
  have incl : {ω | ∃ i, t ≤ |r i ω - ρ i|} ⊆ ⋃ k, E k := by
    rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨assign i, necessary_eccentricity hi (hρ i)
      (he _ _).1 (he _ _).2 (interval i ω).1 (interval i ω).2⟩
  calc
    _ ≤ μ.real (⋃ k, E k) := MeasureTheory.measureReal_mono incl
    _ ≤ ∑ k, μ.real (E k) := MeasureTheory.measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : κ, B := Finset.sum_le_sum fun k _ => tail k
    _ = _ := by simp

end PearsonBounds

namespace PearsonPlaneAngle

/-- The additive correlation error forces a bound on the relative determinant. -/
private theorem normalized {ρ z e t : ℝ} (hρ : |ρ| ≤ 1) (hz : |z| ≤ e)
    (he : 0 ≤ e) (he1 : e < 1) (ht : 0 < t)
    (bad : t ≤ |(ρ+z)/Real.sqrt ((ρ+z)^2+(1-e^2)*(1-ρ^2)) - ρ|) :
    1-e^2 ≤ ((1-t^2/4)/(1+t^2/4))^2 := by
  by_cases hstrict : |ρ| < 1
  · let c := z/e
    have hc : |c| ≤ 1 := by
      dsimp [c]
      by_cases he0 : e = 0
      · simp [he0]
      · rw [abs_div, abs_of_nonneg he, div_le_one (lt_of_le_of_ne he (Ne.symm he0))]
        exact hz
    have hzc : e*c = z := by
      dsimp [c]
      by_cases he0 : e = 0
      · have := abs_le.mp hz
        simp_all
      · field_simp
    obtain ⟨hlo,hhi⟩ := PearsonBounds.gram_angle_interval hstrict he he1 hc
    rw [hzc] at hlo hhi
    have hemin := PearsonBounds.necessary_eccentricity bad hρ he he1 hlo hhi
    have hden : 0 < 1+t^2/4 := by positivity
    have hs := sq_le_sq' ((neg_nonpos.mpr he).trans (div_nonneg ht.le hden.le)) hemin
    rw [div_pow] at hs ⊢
    apply (le_div_iff₀ (sq_pos_of_pos hden)).mpr
    have hs' := (div_le_iff₀ (sq_pos_of_pos hden)).mp hs
    nlinarith
  · have habs : |ρ| = 1 := le_antisymm hρ (le_of_not_gt hstrict)
    have hr : ρ = 1 ∨ ρ = -1 := by
      by_cases h : 0 ≤ ρ
      · exact Or.inl (by simpa [abs_of_nonneg h] using habs)
      · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at habs; linarith)
    obtain ⟨hzn,hzp⟩ := abs_le.mp hz
    rcases hr with h | h
    · subst ρ
      have hpos : 0 < 1+z := by linarith
      simp [Real.sqrt_sq hpos.le, hpos.ne'] at bad
      linarith
    · subst ρ
      have hneg : -1+z < 0 := by linarith
      have heq : (-1+z)/Real.sqrt ((-1+z)^2) = -1 := by
        rw [Real.sqrt_sq_eq_abs,abs_of_neg hneg]
        apply (div_eq_iff (neg_ne_zero.mpr hneg.ne)).mpr
        ring
      norm_num [heq] at bad
      linarith

def dot (A C D x y u v : ℝ) : ℝ := A*x*u+C*(x*v+y*u)+D*y*v

noncomputable def ratio (A C D x y u v : ℝ) : ℝ :=
  dot A C D x y u v / Real.sqrt (dot A C D x y x y * dot A C D u v u v)

noncomputable def relativeDet (A C D : ℝ) : ℝ := 4*(A*D-C^2)/(A+D)^2

/-- A deterministic bad pair forces a small determinant/trace ratio of the common
two-dimensional sample Gram matrix. The zero Gram and parallel loadings are included. -/
theorem bound {A C D x y u v t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (ht : 0<t)
    (bad : t ≤ |ratio A C D x y u v - (x*u+y*v)|) :
    relativeDet A C D ≤ ((1-t^2/4)/(1+t^2/4))^2 := by
  let W := relativeDet A C D
  change W ≤ _
  by_cases hW : 0 < W
  · have htr : 0 < A+D := by
      by_contra! hf
      have hzero : A+D = 0 := by linarith
      simp [W, relativeDet,hzero] at hW
    let ρ := x*u+y*v
    let a := (A-D)/(A+D)
    let b := 2*C/(A+D)
    let f := x*u-y*v
    let g := x*v+y*u
    let z := a*f+b*g
    let e := Real.sqrt (a^2+b^2)
    have hab : a^2+b^2 = 1-W := by
      dsimp [a,b,W,relativeDet]
      field_simp
      ring
    have he : 0 ≤ e := Real.sqrt_nonneg _
    have heq : e^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
    have he1 : e<1 := by nlinarith [sq_nonneg (e-1)]
    have hfg : f^2+g^2=1 := by
      calc
        _ = (x^2+y^2)*(u^2+v^2) := by dsimp [f,g]; ring
        _ = _ := by rw [hx,hu]; norm_num
    have hcross : (x*v-y*u)^2 = 1-ρ^2 := by
      have h : ρ^2+(x*v-y*u)^2=(x^2+y^2)*(u^2+v^2) := by dsimp [ρ]; ring
      nlinarith [show (x^2+y^2)*(u^2+v^2)=1 by rw [hx,hu]; norm_num]
    have hρ : |ρ| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg (x*v-y*u)]⟩
    have hz : |z| ≤ e := by
      have hg : z^2+(a*g-b*f)^2 = (a^2+b^2)*(f^2+g^2) := by dsimp [z]; ring
      rw [hfg,mul_one,← heq] at hg
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_iff).mpr ⟨he, by nlinarith [sq_nonneg (a*g-b*f)]⟩
    have hdot : dot A C D x y u v = (A+D)/2*(ρ+z) := by
      dsimp [dot,ρ,z,a,b,f,g]
      field_simp
      ring
    have hdet : A*D-C^2 = ((A+D)/2)^2*(1-e^2) := by
      rw [heq, hab]
      dsimp [W, relativeDet]
      field_simp
      ring
    have hprod : dot A C D x y x y * dot A C D u v u v =
        ((A+D)/2)^2*((ρ+z)^2+(1-e^2)*(1-ρ^2)) := by
      calc
        _ = (dot A C D x y u v)^2+(A*D-C^2)*(x*v-y*u)^2 := by unfold dot; ring
        _ = _ := by rw [hdot,hdet,hcross]; ring
    have hratio : ratio A C D x y u v =
        (ρ+z)/Real.sqrt ((ρ+z)^2+(1-e^2)*(1-ρ^2)) := by
      rw [ratio, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (A+D)/2), hdot]
      exact mul_div_mul_left _ _ (by positivity : (A+D)/2 ≠ 0)
    rw [hratio] at bad
    have h := normalized hρ hz he he1 ht bad
    linarith
  · exact (le_of_not_gt hW).trans (sq_nonneg _)

end PearsonPlaneAngle

open Matrix
open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate

namespace PlaneFactor

/-- A real positive semidefinite matrix of rank at most two is the Gram
matrix of a two-coordinate real layout, including singular layouts. -/
theorem exists_factor {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hrank : R.rank ≤ 2) :
    ∃ B : Matrix (Fin n) (Fin 2) ℝ, R = B * Bᵀ := by
  classical
  let lam := hR.isHermitian.eigenvalues
  let S := {i : Fin n // lam i ≠ 0}
  have hc : Fintype.card S ≤ 2 :=
    hR.isHermitian.rank_eq_card_non_zero_eigs ▸ hrank
  let ix (p : S) : Fin 2 := (Fintype.equivFin S p).castLE hc
  have hinj : Function.Injective ix := by
    intro a b h
    apply (Fintype.equivFin S).injective
    exact Fin.ext (congrArg (fun p : Fin 2 => p.val) h)
  let D : Matrix (Fin n) (Fin 2) ℝ := fun i t =>
    if h : lam i ≠ 0 then if t = ix ⟨i,h⟩ then Real.sqrt (lam i) else 0 else 0
  have hdiag : D * Dᵀ = diagonal lam := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases hi : lam i = 0
    · by_cases hij : i = j
      · subst j
        simp [D, hi]
      · simp [D, hi, hij, Matrix.diagonal]
    by_cases hj : lam j = 0
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [D, hj, hij, Matrix.diagonal]
    by_cases hij : i = j
    · subst j
      simp [D, hi, Real.mul_self_sqrt (show 0 ≤ lam i from hR.eigenvalues_nonneg i)]
    · rw [diagonal_apply_ne _ hij]
      apply Finset.sum_eq_zero
      intro t _
      have hne : ix ⟨i,hi⟩ ≠ ix ⟨j,hj⟩ :=
        fun h => hij (congrArg Subtype.val (hinj h))
      by_cases ht : t = ix ⟨i,hi⟩ <;> simp [D, hi, hj, ht, hne]
  let U : Matrix (Fin n) (Fin n) ℝ := hR.isHermitian.eigenvectorUnitary
  refine ⟨U * D, ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hdiag, ← Matrix.mul_assoc]
  simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hR.isHermitian.spectral_theorem

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Each output channel is its specified linear combination of the two latent channels. -/
noncomputable def layout {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) : Vec 2 →L[ℝ] Vec n :=
  B.toEuclideanLin.toContinuousLinearMap

theorem layout_apply {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Vec 2) (i : Fin n) :
    layout B x i = ∑ j, B i j * x j := rfl

theorem map_gaussian {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) :
    MeasurePreserving (layout B) (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (multivariateGaussian 0 (B * Bᵀ)) := by
  let L := layout B
  change MeasurePreserving L _ _
  refine ⟨L.continuous.measurable, ?_⟩
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · let row (p : Fin n) : Vec 2 := WithLp.toLp 2 (B p)
    have sel (p : Fin n) : (fun u => inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis p) u) ∘ L =
        fun u => inner ℝ (row p) u := by
      ext u
      simp [PiLp.inner_apply, row, L, layout_apply, mul_comm]
    rw [sel, sel, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian (Matrix.PosSemidef.one),
      covarianceBilin_multivariateGaussian (by simpa using Matrix.posSemidef_self_mul_conjTranspose B)]
    · simp [row, Matrix.mul_apply, dotProduct]
    · exact IsGaussian.memLp_two_id
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

end PlaneFactor

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace PlaneFactor

noncomputable def liftTable {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) :
    Table n T := fun a => layout B (x a)

theorem lift_law {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) :
    MeasurePreserving (liftTable (T := T) B)
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (B * Bᵀ))) := by
  have mp := map_gaussian B
  refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
  change (Measure.pi _).map (fun x k => layout B (x k)) = _
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  exact congrArg Measure.pi (funext (fun _ => mp.map_eq))

theorem mean_lift {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) (i : Fin n) :
    empiricalMean (liftTable B x) i = B i 0 * empiricalMean x 0 + B i 1 * empiricalMean x 1 := by
  simp only [empiricalMean, liftTable, layout_apply, Fin.sum_univ_two, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

def form (a c d u v p q : ℝ) : ℝ := u*p*a + (u*q+v*p)*c + v*q*d

theorem cross_lift {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) (i j : Fin n) :
    crossSum (liftTable B x) i j = form (crossSum x 0 0) (crossSum x 0 1) (crossSum x 1 1)
      (B i 0) (B i 1) (B j 0) (B j 1) := by
  let y (k : Fin T) (p : Fin 2) := x k p - empiricalMean x p
  have h (k : Fin T) (p : Fin n) :
      liftTable B x k p - empiricalMean (liftTable B x) p = B p 0 * y k 0 + B p 1 * y k 1 := by
    rw [mean_lift]
    simp only [liftTable, layout_apply, Fin.sum_univ_two, y]
    ring
  unfold crossSum
  simp only [h]
  unfold form
  change _ = _ * (∑ k, y k 0 * y k 0) + _ * (∑ k, y k 0 * y k 1) + _ * (∑ k, y k 1 * y k 1)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem measurable_bad {n T : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    MeasurableSet (bad (T := T) R t) := by
  classical
  simp only [bad, Set.setOf_exists]
  refine MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => ?_))
  by_cases h : i < j
  · simp only [h,true_and]
    apply measurableSet_le measurable_const
    dsimp [pearson,crossSum,empiricalMean]
    fun_prop
  · simp [h]

end PlaneFactor

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Matrix Set

namespace PlaneFactor

/-- Every error in a rank-two layout is witnessed by the same latent
two-channel centered Gram. The right hand side is independent of the layout. -/
theorem simultaneous_comparison : OMA.R_mo_215710_R1_H1_R1.H2 := by
  intro n T hT R hR diag hr t ht ht'
  obtain ⟨B,rfl⟩ := exists_factor hR hr
  let P := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (B * Bᵀ))
  have meas := measurable_bad (T := T) (B * Bᵀ) t
  have mp : MeasurePreserving (liftTable B) P Q := lift_law B
  have hrow (i j : Fin n) : (B * Bᵀ) i j = B i 0 * B j 0 + B i 1 * B j 1 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  have unit (i : Fin n) : B i 0 ^ 2 + B i 1 ^ 2 = 1 := by
    simpa [hrow,pow_two] using diag i
  change Q.real (bad (B * Bᵀ) t) ≤ P.real _
  rw [Measure.real, ← mp.map_eq, Measure.map_apply mp.measurable meas]
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  rintro x ⟨i,j,hij,err⟩
  have pos (k : Fin 2) : 0 ≤ crossSum x k k :=
    Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
  let A := crossSum x 0 0
  let C := crossSum x 0 1
  let D := crossSum x 1 1
  have bil (p q : Fin n) : crossSum (liftTable B x) p q =
      PearsonPlaneAngle.dot A C D (B p 0) (B p 1) (B q 0) (B q 1) := by
    rw [cross_lift]
    dsimp [form,PearsonPlaneAngle.dot,A,C,D]
    ring
  have hh : t ≤ |PearsonPlaneAngle.ratio A C D (B i 0) (B i 1) (B j 0) (B j 1) -
      (B i 0 * B j 0 + B i 1 * B j 1)| := by
    change t ≤ |pearson (liftTable B x) i j - _| at err
    simpa only [pearson, bil, hrow, PearsonPlaneAngle.ratio] using err
  exact PearsonPlaneAngle.bound (pos 0) (pos 1) (unit i) (unit j) ht hh

end PlaneFactor

theorem PearsonComplete.geometry : OMA.R_mo_215710_R1_H1_R1.H2 := PlaneFactor.simultaneous_comparison

/-! Exact determinant law for a centered standard two-channel Gaussian sample. -/

section
open MeasureTheory ProbabilityTheory

namespace PearsonPlane

private theorem char_series {E : Type*} [MeasurableSpace E] (M : Measure E) [IsFiniteMeasure M]
    (Z : E → ℝ) (hZ : Measurable Z) (hz : ∀ᵐ x ∂M, |Z x| ≤ 1) (t : ℝ) :
    HasSum (fun n : ℕ => ((t : ℂ)*Complex.I)^n / n.factorial * (∫ x, (Z x)^n ∂M : ℝ))
      (charFun (M.map Z) t) := by
  let w : ℂ := (t : ℂ)*Complex.I
  let F (n : ℕ) (x : E) : ℂ := (w*(Z x : ℂ))^n / n.factorial
  have sum := hasSum_integral_of_dominated_convergence (F := F) (μ := M)
    (f := fun x => Complex.exp (w*(Z x : ℂ))) (fun n _ => ‖w‖^n / n.factorial)
    (fun n => by dsimp [F]; fun_prop) (fun n => ?_) (ae_of_all _ fun _ => Real.summable_pow_div_factorial _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [charFun_apply_real,integral_map hZ.aemeasurable (by fun_prop)]
    convert! sum using 1
    · funext n
      change w^n/n.factorial * ((∫ x, (Z x)^n ∂M : ℝ) : ℂ) = _
      rw [← integral_complex_ofReal (f := fun x => (Z x)^n),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,Complex.ofReal_pow,mul_pow]
      ring
    · apply integral_congr_ae
      filter_upwards with x
      dsimp [w]
      congr 1
      ring
  · filter_upwards [hz] with x hx
    simp only [F,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg w) hx) _) (by positivity)
  · rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable _).hasSum

/-- Moments on a bounded interval determine a finite real measure. The
exponential series is dominated uniformly on the interval. -/
theorem bounded_law_of_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ x ∂P, |X x| ≤ 1) (hy : ∀ᵐ x ∂Q, |Y x| ≤ 1)
    (mom : ∀ n : ℕ, (∫ x, (X x)^n ∂P) = ∫ x, (Y x)^n ∂Q) :
    P.map X = Q.map Y := by
  apply Measure.ext_of_charFun
  funext t
  apply (char_series P X hX hx t).unique
  simpa only [← mom] using char_series Q Y hY hy t

/-- Nonnegative real variables are determined by their Laplace transforms
already at the nonnegative integers, via the bounded variable exp(-X). -/
theorem nonnegative_law_of_laplace {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ x ∂P, 0 ≤ X x) (hy : ∀ᵐ x ∂Q, 0 ≤ Y x)
    (mom : ∀ n : ℕ, (∫ x, Real.exp (n * -X x) ∂P) = ∫ x, Real.exp (n * -Y x) ∂Q) :
    P.map X = Q.map Y := by
  let f (x : ℝ) := Real.exp (-x)
  let g (x : ℝ) := -Real.log x
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have hb (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ 1 := by
    simp [f,abs_of_pos (Real.exp_pos _),hx]
  have eq : P.map (f ∘ X) = Q.map (f ∘ Y) := by
    apply bounded_law_of_moments P Q _ _ (mf.comp hX) (mf.comp hY)
      (hx.mono fun _ h => hb _ h) (hy.mono fun _ h => hb _ h)
    intro n
    simpa only [Function.comp_apply,f,← Real.exp_nat_mul] using mom n
  have a := congrArg (Measure.map g) eq
  rw [Measure.map_map mg (mf.comp hX),Measure.map_map mg (mf.comp hY)] at a
  simpa [f,g,Function.comp_def] using a

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators RealInnerProductSpace

namespace PearsonPlane

noncomputable def energy {n : ℕ} (x : Row n) : ℝ := ∑ i, (x i)^2

noncomputable def centeredEnergy {n : ℕ} (x : Row n) : ℝ :=
  ∑ i, (x i-(∑ j, x j)/n)^2

theorem rotate_mean_dimension (n : ℕ) :
    ∃ U : Row (n+1) ≃ₗᵢ[ℝ] Row (n+1), ∀ x : Row (n+1),
      centeredEnergy x = ∑ i : Fin n, ((U x) i.succ)^2 := by
  let v : Row (n+1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let s := Real.sqrt ((n+1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = ((n+1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.norm_eq_one 0
  have hvn : ‖v‖ = ‖s • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,he,mul_one,← sq_eq_sq₀ (norm_nonneg _) hs.le,
      EuclideanSpace.real_norm_sq_eq,hs2]
    simp [v]
  let U := Submodule.reflection (ℝ ∙ (v-s • e))ᗮ
  have huv : U v = s • e := Submodule.reflection_sub hvn
  refine ⟨U,fun x => ?_⟩
  have hsum : (∑ i, x i) = s*(U x) 0 := by
    have eq := U.inner_map_map v x
    rw [huv,real_inner_smul_left,EuclideanSpace.basisFun_inner] at eq
    simpa [PiLp.inner_apply,v] using eq.symm
  have total : (∑ i, (x i)^2) = ((U x) 0)^2 + ∑ i : Fin n, ((U x) i.succ)^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq,← U.norm_map x, EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  unfold centeredEnergy
  simp_rw [sub_sq,Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,← Finset.mul_sum,total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hsum,← hs2]
  field_simp
  ring

/-- Centering n+1 independent Gaussian observations removes precisely one
Gaussian degree of freedom. The remaining energy has the same distribution
as the sum of squares of n uncentered standard normal observations. -/
theorem centered_energy_law (n : ℕ) :
    (stdGaussian (Row (n+1))).map centeredEnergy = (stdGaussian (Row n)).map energy := by
  obtain ⟨U,hU⟩ := rotate_mean_dimension n
  let tail (x : Row (n+1)) : Row n := WithLp.toLp 2 fun i => x i.succ
  have cov : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [Matrix.submatrix,Matrix.one_apply]
  have mt : MeasurePreserving tail (stdGaussian (Row (n+1))) (stdGaussian (Row n)) := by
    simpa only [cov,multivariateGaussian_zero_one] using
      OMA.R_mo_215710_R1.select_normal Fin.succ (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) Matrix.PosSemidef.one
  have mu : MeasurePreserving U (stdGaussian _) (stdGaussian _) := ⟨U.continuous.measurable,stdGaussian_map U⟩
  have meas : Measurable (energy (n := n)) := by unfold energy; fun_prop
  have eq : centeredEnergy = energy ∘ (tail ∘ U) := funext hU
  rw [eq, ← Measure.map_map meas (mt.comp mu).measurable, (mt.comp mu).map_eq]

/-- Columns of the standard two-channel data array are independent standard
Gaussian vectors in the full recording space before any centering. -/
theorem columns_preserving (T : ℕ) :
    MeasurePreserving (fun x : Table 2 T => (WithLp.toLp 2 (fun k => x k 0), WithLp.toLp 2 (fun k => x k 1)))
      (Measure.pi fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((stdGaussian (Row T)).prod (stdGaussian (Row T))) := by
  let G := gaussianReal 0 1
  have norm (n : ℕ) : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Row n)
      (Measure.pi fun _ : Fin n => G) (stdGaussian (Row n)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have coords : MeasurePreserving (WithLp.ofLp : Row 2 → Fin 2 → ℝ)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Measure.pi fun _ : Fin 2 => G) := by
    refine ⟨by fun_prop,?_⟩
    rw [multivariateGaussian_zero_one,← (norm 2).map_eq,Measure.map_map (by fun_prop) (norm 2).measurable]
    exact Measure.map_id
  have row := (measurePreserving_finTwoArrow G).comp coords
  have rows := measurePreserving_pi (fun _ : Fin T => _) (fun _ => _) (fun _ => row)
  have sep := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin T) (fun _ => G) (fun _ => G)
  have pack : MeasurePreserving (Prod.map (WithLp.toLp 2) (WithLp.toLp 2))
      ((Measure.pi (fun _ : Fin T => G)).prod (Measure.pi (fun _ : Fin T => G)))
      ((stdGaussian (Row T)).prod (stdGaussian (Row T))) := by
    refine ⟨(norm T).measurable.prodMap (norm T).measurable,?_⟩
    rw [← Measure.map_prod_map _ _ (norm T).measurable (norm T).measurable,(norm T).map_eq]
  exact pack.comp (sep.comp rows)

theorem centered_contrast_law (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
    let E := (stdGaussian (Row n)).map energy
    (E.prod E).map (fun p => (p.1-p.2)/(p.1+p.2)) := by
  dsimp only
  let C (x : Table 2 (n+1)) := (WithLp.toLp 2 (fun k => x k 0),WithLp.toLp 2 (fun k => x k 1))
  let g (p : ℝ × ℝ) := (p.1-p.2)/(p.1+p.2)
  have hcoord := columns_preserving (n+1)
  have hm : Measurable (centeredEnergy (n := n+1)) := by unfold centeredEnergy; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hc (x : Table 2 (n+1)) (i : Fin 2) :
      crossSum x i i = centeredEnergy (WithLp.toLp 2 (fun k => x k i)) := by
    simp [crossSum,centeredEnergy,empiricalMean,sq]
  have eq : (fun x : Table 2 (n+1) => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
      (g ∘ (Prod.map centeredEnergy centeredEnergy)) ∘ C := by funext x; simp [hc,g,C]
  rw [eq,← Measure.map_map (hg.comp (hm.prodMap hm)) hcoord.measurable,hcoord.map_eq,
    ← Measure.map_map hg (hm.prodMap hm),← Measure.map_prod_map _ _ hm hm,centered_energy_law]

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators ENNReal

namespace PearsonPlane

theorem gamma_laplace {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s*x) ∂gammaMeasure a r) = (r/(r+s))^a := by
  have hp : 0 < r+s := by linarith
  let c := (r/(r+s))^a
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have tilt (x : ℝ) :
      gammaPDF a r x * ENNReal.ofReal (Real.exp (-s*x)) =
      ENNReal.ofReal c * gammaPDF a (r+s) x := by
    rw [gammaPDF,gammaPDF,← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),← ENNReal.ofReal_mul hc]
    congr 1
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal,if_pos hx]
      rw [mul_assoc,← Real.exp_add]
      change _ = ((r/(r+s))^a) * _
      rw [Real.div_rpow hr.le hp.le,show -(r*x)+ -s*x = -((r+s)*x) by ring]
      field_simp [(Real.rpow_pos_of_pos hp a).ne']
    · simp [gammaPDFReal,hx]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop)]
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul₀ (by unfold gammaPDF; fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply,tilt]
  rw [lintegral_const_mul'' _ (by unfold gammaPDF; fun_prop),lintegral_gammaPDF_eq_one ha hp,
    mul_one,ENNReal.toReal_ofReal hc]

theorem gaussian_square_laplace {s : ℝ} (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s*x^2/2) ∂gaussianReal 0 1) = 1/Real.sqrt (1+s) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
  have ex (x : ℝ) : (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) *
      Real.exp (-s*x^2/2) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((1+s)/2)*x^2) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [ex]
  rw [integral_const_mul,integral_gaussian]
  have he : Real.pi/((1+s)/2) = 2*Real.pi/(1+s) := by field_simp
  rw [he,Real.sqrt_div (by positivity)]
  field_simp

theorem energy_laplace (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : Row n, Real.exp (-s*(energy z/2)) ∂stdGaussian (Row n)) = (1/(1+s)) ^ ((n : ℝ)/2) := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by unfold energy; fun_prop)]
  have f (x : Fin n → ℝ) : Real.exp (-s*(energy (WithLp.toLp 2 x)/2)) =
      ∏ i, Real.exp (-s*(x i)^2/2) := by
    rw [← Real.exp_sum]
    congr 1
    unfold energy
    simp only [← Finset.sum_div,← Finset.mul_sum]
    ring
  simp_rw [f]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-s*x^2/2)),gaussian_square_laplace hs,
    Fintype.card_fin,show 1/Real.sqrt (1+s) = Real.sqrt (1/(1+s)) by rw [Real.sqrt_div zero_le_one,Real.sqrt_one],Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem gamma_pos_ae (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  have hc : ∀ᵐ x ∂gammaMeasure a r, x ≠ 0 :=
    (withDensity_absolutelyContinuous volume (gammaPDF a r)).ae_le (Measure.ae_ne volume 0)
  have hnon : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
    rw [ae_iff]
    have hset : MeasurableSet {x : ℝ | ¬ 0 ≤ x} := measurableSet_Ici.compl
    change (volume.withDensity (gammaPDF a r)) {x : ℝ | ¬ 0 ≤ x} = 0
    rw [withDensity_apply _ hset]
    exact setLIntegral_eq_zero hset fun x hx => gammaPDF_of_neg (lt_of_not_ge hx)
  filter_upwards [hc,hnon] with x hn hpos
  exact lt_of_le_of_ne hpos (Ne.symm hn)

/-- The sum of squared standard Gaussian coordinates, divided by two,
has a unit-rate gamma law in every positive dimension. -/
theorem half_energy_gamma (n : ℕ) (hn : 0 < n) :
    (stdGaussian (Row n)).map (fun x => energy x/2) = gammaMeasure ((n:ℝ)/2) 1 := by
  have ha : 0 < (n:ℝ)/2 := by positivity
  have : IsProbabilityMeasure (gammaMeasure ((n:ℝ)/2) 1) := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  rw [← Measure.map_id (μ := gammaMeasure ((n:ℝ)/2) 1)]
  have hm : Measurable (fun x : Row n => energy x/2) := by unfold energy; fun_prop
  apply nonnegative_law_of_laplace _ _ _ _ hm measurable_id
    (ae_of_all _ fun x => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    ((gamma_pos_ae _ _).mono fun _ h => h.le)
  intro k
  simp only [id_eq,← neg_mul_eq_mul_neg]
  simpa only [neg_mul] using (energy_laplace n (Nat.cast_nonneg k)).trans
    (gamma_laplace ha zero_lt_one (Nat.cast_nonneg k)).symm

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace PearsonPlane
namespace GammaRatio

private noncomputable def density (a r x : ℝ) : ℝ≥0∞ :=
  if 0 < x then gammaPDF a r x else 0

private theorem measurable_density (a r : ℝ) : Measurable (density a r) := by
  unfold density gammaPDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)

private theorem density_ae (a r : ℝ) : density a r =ᵐ[volume] gammaPDF a r := by
  have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [density, h.not_gt, gammaPDF_of_neg h]
  · simp [density, h]

private theorem integrate_gamma {a r : ℝ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂gammaMeasure a r) = ∫⁻ x, density a r x * f x := by
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (by unfold gammaPDF; fun_prop) hf]
  apply lintegral_congr_ae
  filter_upwards [density_ae a r] with x hx
  simp [hx]

private theorem scale (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ u, ENNReal.ofReal s * f (s*u) := by
  calc
    _ = ∫⁻ x, f x ∂(ENNReal.ofReal |s| • Measure.map (fun u : ℝ => s*u) volume) := by
      rw [Real.smul_map_volume_mul_left hs.ne']
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), abs_of_pos hs]
      exact (lintegral_const_mul (ENNReal.ofReal s)
        (show Measurable (fun u : ℝ => f (s*u)) from hf.comp (by fun_prop))).symm

private theorem density_factor (a b r s u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) :
    ENNReal.ofReal s * (density a r (s*u) * density b r (s-s*u)) =
      density (a+b) r s * betaPDF a b u := by
  by_cases hu : 0 < u
  · by_cases hu' : u < 1
    · have hsu := mul_pos hs hu
      have hv : 0 < 1-u := by linarith
      have hsv : 0 < s-s*u := by nlinarith [mul_pos hs hv]
      simp only [density, if_pos hsu, if_pos hsv, if_pos hs]
      simp only [gammaPDF, betaPDF]
      rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr _), ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) hr s)]
      congr 1
      simp only [gammaPDFReal, if_pos hsu.le, if_pos hsv.le, if_pos hs.le, betaPDFReal,
        if_pos (And.intro hu hu'), beta]
      rw [show s-s*u=s*(1-u) by ring, Real.mul_rpow hs.le hu.le, Real.mul_rpow hs.le hv.le,
        Real.rpow_add hr a b]
      have he : exp (-(r*(s*u))) * exp (-(r*(s*(1-u)))) = exp (-(r*s)) := by
        rw [← exp_add]; congr 1; ring
      have hp : s * (s^(a-1) * s^(b-1)) = s^(a+b-1) := by
        calc
          _ = s^(1:ℝ) * (s^(a-1) * s^(b-1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
      have hga := (Real.Gamma_pos_of_pos ha).ne'
      have hgb := (Real.Gamma_pos_of_pos hb).ne'
      have hgab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
      calc
        _ = ((r^a*r^b) / (Real.Gamma a * Real.Gamma b)) *
            (s * (s^(a-1)*s^(b-1))) * (exp (-(r*(s*u))) * exp (-(r*(s*(1-u))))) *
            (u^(a-1)*(1-u)^(b-1)) := by field_simp
        _ = _ := by rw [he, hp]; field_simp
    · have hn : ¬ 0 < s-s*u := by
        nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (le_of_not_gt hu'))]
      simp [density, hn, betaPDF_eq_zero_of_one_le (le_of_not_gt hu')]
  · have hn : ¬ 0 < s*u := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hu))
    simp [density, hn, betaPDF_eq_zero_of_nonpos (le_of_not_gt hu)]

private theorem fiber (a b r s : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (density a r x * density b r (s-x)) * f (x/s)) =
      density (a+b) r s * ∫⁻ u, betaPDF a b u * f u := by
  by_cases hs : 0 < s
  · rw [scale s hs _ (by
      exact ((measurable_density ..).mul ((measurable_density ..).comp (by fun_prop))).mul
        (hf.comp (by fun_prop)))]
    calc
      _ = ∫⁻ u, density (a+b) r s * (betaPDF a b u * f u) := by
        apply lintegral_congr
        intro u
        rw [← mul_assoc, density_factor _ _ _ _ _ ha hb hr hs, mul_div_cancel_left₀ _ hs.ne',
          mul_assoc]
      _ = _ := lintegral_const_mul _ ((by unfold betaPDF; fun_prop : Measurable (betaPDF a b)).mul hf)
  · have hzero (x : ℝ) : density a r x * density b r (s-x) = 0 := by
      by_cases hx : 0 < x
      · have hx' : ¬ 0 < s-x := by linarith
        simp [density, hx']
      · simp [density, hx]
    simp_rw [hzero, zero_mul, lintegral_zero]
    simp [density, hs]

theorem common_rate {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) =
      betaMeasure a b := by
  let := isProbabilityMeasure_gammaMeasure ha hr
  let := isProbabilityMeasure_gammaMeasure hb hr
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_prod (fun p : ℝ × ℝ => f (p.1/(p.1+p.2)))
    (by fun_prop)]
  change (∫⁻ x, ∫⁻ y, f (x/(x+y)) ∂gammaMeasure b r ∂gammaMeasure a r) = _
  rw [integrate_gamma _ (by fun_prop)]
  have innerGamma (x : ℝ) : (∫⁻ y, f (x/(x+y)) ∂gammaMeasure b r) =
      ∫⁻ y, density b r y * f (x/(x+y)) :=
    integrate_gamma _ (hf.comp (by fun_prop))
  simp_rw [innerGamma]
  calc
    _ = ∫⁻ x, ∫⁻ y, (density a r x * density b r y) * f (x/(x+y)) := by
      apply lintegral_congr
      intro x
      simp_rw [mul_assoc]
      exact (lintegral_const_mul (density a r x)
        (show Measurable (fun y : ℝ => density b r y * f (x/(x+y))) from
          (measurable_density ..).mul (hf.comp (by fun_prop)))).symm
    _ = ∫⁻ x, ∫⁻ s, (density a r x * density b r (s-x)) * f (x/s) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_add_left_eq_self (fun s : ℝ => (density a r x * density b r (s-x)) * f (x/s)) x]
      simp
    _ = ∫⁻ s, ∫⁻ x, (density a r x * density b r (s-x)) * f (x/s) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (((measurable_density ..).comp measurable_fst).mul
        ((measurable_density ..).comp (by fun_prop))).mul (hf.comp (by fun_prop))
    _ = _ := by
      simp_rw [fiber _ _ _ _ ha hb hr f hf]
      rw [lintegral_mul_const _ (measurable_density ..), lintegral_congr_ae (density_ae (a+b) r),
        lintegral_gammaPDF_eq_one (add_pos ha hb) hr, one_mul, betaMeasure,
        lintegral_withDensity_eq_lintegral_mul _ (by unfold betaPDF; fun_prop) hf]
      rfl

end GammaRatio

theorem gamma_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) =
      betaMeasure a b := GammaRatio.common_rate ha hb zero_lt_one

end PearsonPlane
end

section
/-! The normalized complex sample scatter has twice the phase of the
observations. Its modulus is the eccentricity of the two-channel sample. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators RealInnerProductSpace

namespace PearsonPlane

noncomputable def mean {T : ℕ} (z : Fin T → ℂ) : ℂ := (∑ i, z i) / T

noncomputable def scatter {T : ℕ} (z : Fin T → ℂ) : ℂ :=
  (∑ i, (z i - mean z)^2) / ((∑ i, Complex.normSq (z i - mean z) : ℝ) : ℂ)

theorem measurable_scatter (T : ℕ) : Measurable (scatter (T := T)) := by
  unfold scatter mean
  fun_prop

theorem scatter_rotated {T : ℕ} (u : Circle) (z : Fin T → ℂ) :
    scatter (fun i => (u : ℂ) * z i) = (u : ℂ)^2 * scatter z := by
  have hm : mean (fun i => (u : ℂ) * z i) = u * mean z := by
    unfold mean
    rw [← Finset.mul_sum,mul_div_assoc]
  simp_rw [scatter,hm,← mul_sub, mul_pow,Complex.normSq_mul, Circle.normSq_coe,one_mul]
  rw [← Finset.mul_sum,mul_div_assoc]

theorem iid_rotation (T : ℕ) (u : Circle) :
    MeasurePreserving (fun z : Fin T → ℂ => fun i => (u : ℂ) * z i)
      (Measure.pi (fun _ : Fin T => stdGaussian ℂ)) (Measure.pi (fun _ : Fin T => stdGaussian ℂ)) := by
  have mp : MeasurePreserving (fun z : ℂ => (u : ℂ)*z) (stdGaussian ℂ) (stdGaussian ℂ) :=
    ⟨by fun_prop,stdGaussian_map (_root_.rotation u)⟩
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  simp [mp.map_eq]

theorem scatter_circular (T : ℕ) (u : Circle) :
    let P := Measure.pi (fun _ : Fin T => stdGaussian ℂ)
    (P.map scatter).map (fun z : ℂ => (u : ℂ)*z) = P.map scatter := by
  dsimp only
  obtain ⟨a,rfl⟩ := Circle.exp_surjective u
  let v := Circle.exp (a/2)
  have hv : v^2 = Circle.exp a := by
    rw [sq,← Circle.exp_add]
    congr 1
    ring
  have heq : (fun w : ℂ => ((Circle.exp a : Circle) : ℂ) * w) ∘ scatter =
      (scatter (T := T)) ∘ (fun z : Fin T → ℂ => fun i => (v : ℂ)* z i) := by
    funext z
    simp only [Function.comp_apply,scatter_rotated,← hv,Circle.coe_pow]
  rw [Measure.map_map (by fun_prop) (measurable_scatter T),heq,
    ← Measure.map_map (measurable_scatter T) (iid_rotation T v).measurable,
    (iid_rotation T v).map_eq]

theorem eq_of_circular_real_marginal (P Q : Measure ℂ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hp : ∀ u : Circle, P.map (fun z => (u : ℂ)*z) = P)
    (hq : ∀ u : Circle, Q.map (fun z => (u : ℂ)*z) = Q)
    (hre : P.map Complex.re = Q.map Complex.re) : P = Q := by
  have project (M : Measure ℂ) (hm : ∀ u : Circle, M.map (fun z => (u : ℂ)*z) = M)
      (u : Circle) (r : ℝ) :
      charFun M (_root_.rotation u (r : ℂ)) = charFun (M.map Complex.re) r := by
    rw [charFun_apply,charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    conv_lhs => rw [← hm u]
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp (↑(inner ℝ (_root_.rotation u x) (_root_.rotation u (r : ℂ))) * Complex.I) = _
    rw [(_root_.rotation u).inner_map_map]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
  apply Measure.ext_of_charFun
  funext t
  have ht : _root_.rotation (Circle.exp t.arg) (‖t‖ : ℂ) = t := by
    change Complex.exp (t.arg*Complex.I) * ‖t‖ = t
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [← ht, project P hp,project Q hq,hre]

noncomputable def complexTable {T : ℕ} (x : Table 2 T) : Fin T → ℂ :=
  fun k => Complex.orthonormalBasisOneI.repr.symm (x k)

theorem complexTable_preserving (T : ℕ) : MeasurePreserving (complexTable (T := T))
    (Measure.pi fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Measure.pi fun _ : Fin T => stdGaussian ℂ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have mp : MeasurePreserving e (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (stdGaussian ℂ) :=
    ⟨e.continuous.measurable,by rw [multivariateGaussian_zero_one]; exact stdGaussian_map e⟩
  refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
  change (Measure.pi _).map (fun x k => e (x k)) = _
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  simp only [mp.map_eq]

theorem scatter_components {T : ℕ} (x : Table 2 T) :
    (scatter (complexTable x)).re =
      (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1) ∧
    (scatter (complexTable x)).im =
      (2*crossSum x 0 1)/(crossSum x 0 0 + crossSum x 1 1) := by
  let z := complexTable x
  have re (k : Fin T) : (z k).re = x k 0 := by simp [z,complexTable]
  have im (k : Fin T) : (z k).im = x k 1 := by simp [z,complexTable]
  have mr : (mean z).re = empiricalMean x 0 := by simp [mean,empiricalMean, Complex.re_sum, re]
  have mi : (mean z).im = empiricalMean x 1 := by simp [mean,empiricalMean, Complex.im_sum, im]
  have den : (∑ k, Complex.normSq (z k - mean z)) = crossSum x 0 0 + crossSum x 1 1 := by
    simp [Complex.normSq_apply, Complex.sub_re,Complex.sub_im,re,im,mr,mi,crossSum,Finset.sum_add_distrib]
  have rr : (∑ k, (z k-mean z)^2).re = crossSum x 0 0-crossSum x 1 1 := by
    simp [sq,Complex.re_sum,Complex.mul_re,re,im,mr,mi,crossSum,Finset.sum_sub_distrib]
  have ii : (∑ k, (z k-mean z)^2).im = 2*crossSum x 0 1 := by
    simp [sq,Complex.im_sum,Complex.mul_im,re,im,mr,mi,crossSum,Finset.sum_add_distrib,mul_comm]
    ring
  change (scatter z).re = _ ∧ (scatter z).im = _
  simp only [scatter,Complex.div_ofReal_re,Complex.div_ofReal_im,den,rr,ii,and_self]

theorem determinant_from_scatter {T : ℕ} (x : Table 2 T) (ht : crossSum x 0 0+crossSum x 1 1 ≠ 0) :
    4*(crossSum x 0 0*crossSum x 1 1-(crossSum x 0 1)^2)/(crossSum x 0 0 + crossSum x 1 1)^2 =
      1-Complex.normSq (scatter (complexTable x)) := by
  rw [Complex.normSq_apply,(scatter_components x).1,(scatter_components x).2]
  field_simp
  ring

theorem trace_ne_zero {T : ℕ} (hT : 2 ≤ T) :
    ∀ᵐ x : Table 2 T ∂Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      crossSum x 0 0+crossSum x 1 1 ≠ 0 := by
  let P := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Q := Measure.pi (fun _ : Fin T => P)
  let G := gaussianReal 0 1
  let i : Fin T := ⟨0,by omega⟩
  let j : Fin T := ⟨1,by omega⟩
  let F (k : Fin T) (x : Table 2 T) := x k 0
  have ev : MeasurePreserving (fun z : Row 2 => z 0) P G := by
    simpa [P,G] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : Row 2)) (i := (0 : Fin 2)) (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef))
  have mp (k : Fin T) : MeasurePreserving (F k) Q G :=
    ev.comp (measurePreserving_eval (fun _ : Fin T => P) k)
  have ind : iIndepFun F Q := iIndepFun_pi (fun _ => ev.measurable.aemeasurable)
  have hj : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have pair := (ind.indepFun hj).map_prod_eq_prod_map_map (mp i).measurable.aemeasurable (mp j).measurable.aemeasurable
  rw [(mp i).map_eq,(mp j).map_eq] at pair
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hdiag : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have zero : (G.prod G) diag = 0 := by
    rw [Measure.prod_apply hdiag]
    have hd (v : ℝ) : (Prod.mk v ⁻¹' diag) = {v} := by ext y; simp [diag,eq_comm]
    simp [hd]
  have diff : ∀ᵐ x ∂Q, F i x ≠ F j x := by
    rw [ae_iff]
    rw [← pair,Measure.map_apply ((mp i).measurable.prodMk (mp j).measurable) hdiag] at zero
    simpa [diag] using zero
  filter_upwards [diff] with x hx
  intro hzero
  have nonneg (k : Fin 2) : 0 ≤ crossSum x k k := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have h0 : crossSum x 0 0 = 0 := by linarith [nonneg 0,nonneg 1]
  have term := (Finset.sum_eq_zero_iff_of_nonneg fun (k : Fin T) _ =>
      mul_self_nonneg (x k 0 - empiricalMean x 0)).mp h0
  have h (k : Fin T) : x k 0 = empiricalMean x 0 := by
    simpa [sub_eq_zero] using (mul_self_eq_zero.mp (term k (Finset.mem_univ _)))
  exact hx ((h i).trans (h j).symm)

/-- Equality of one scalar contrast identifies the entire circular scatter
law. Pushing along its squared radius then gives the centered determinant
law, with zero sample trace removed on a proved null set. -/
theorem determinant_law_of_contrast {T : ℕ} (hT : 2 ≤ T) (M : Measure ℂ) [IsFiniteMeasure M]
    (circular : ∀ u : Circle, M.map (fun z => (u : ℂ)*z) = M)
    (first : (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) = M.map Complex.re) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
        (crossSum x 0 0 + crossSum x 1 1)^2) = M.map (fun z => 1-Complex.normSq z) := by
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let P := Measure.pi (fun _ : Fin T => stdGaussian ℂ)
  have mp := complexTable_preserving T
  have hs : Q.map (scatter ∘ complexTable) = P.map scatter := by
    rw [← Measure.map_map (measurable_scatter T) mp.measurable,mp.map_eq]
  have eqM : P.map scatter = M := by
    apply eq_of_circular_real_marginal _ _ (scatter_circular T) circular
    rw [← hs,Measure.map_map Complex.measurable_re ((measurable_scatter T).comp mp.measurable)]
    have hre : Complex.re ∘ (scatter ∘ complexTable) = (fun x : Table 2 T =>
        (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) := by
      funext x
      exact (scatter_components x).1
    rw [hre]
    exact first
  rw [← eqM, ← hs,Measure.map_map (by fun_prop) ((measurable_scatter T).comp mp.measurable)]
  apply Measure.map_congr
  filter_upwards [trace_ne_zero hT] with x hx
  exact determinant_from_scatter x hx

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_215710

namespace PearsonPlane

noncomputable local instance circleMeasureDiskReference : MeasurableSpace Circle := borel Circle
local instance circleBorelDiskReference : BorelSpace Circle := ⟨rfl⟩

noncomputable def phase : Measure Circle := Measure.haarMeasure ⊤
  deriving Measure.IsHaarMeasure

instance : IsProbabilityMeasure phase := ⟨Measure.haarMeasure_self⟩

noncomputable def fromPolar (p : ℝ × Circle) : ℂ := (Real.sqrt (1-p.1) : ℂ) * (p.2 : ℂ)

noncomputable def disk (a : ℝ) : Measure ℂ := ((betaMeasure a 1).prod phase).map fromPolar

theorem disk_circular {a : ℝ} (ha : 0 < a) (u : Circle) :
    (disk a).map (fun z => (u : ℂ)*z) = disk a := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have rot := measurePreserving_mul_left phase u
  have hpos : (fun z : ℂ => (u : ℂ)*z) ∘ fromPolar = fromPolar ∘ Prod.map id (fun v : Circle => u*v) := by
    funext p
    simp [fromPolar,mul_left_comm]
  rw [disk,Measure.map_map (by fun_prop) m,hpos,← Measure.map_map m (measurable_id.prodMap rot.measurable),
    ← Measure.map_prod_map _ _ measurable_id rot.measurable,Measure.map_id,rot.map_eq]

theorem disk_radius {a : ℝ} (ha : 0 < a) : (disk a).map (fun z => 1-Complex.normSq z) = betaMeasure a 1 := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have bound : ∀ᵐ w ∂betaMeasure a 1, w ≤ 1 := by
    rw [ae_iff]
    change (volume.withDensity (betaPDF a 1)) {w : ℝ | ¬ w ≤ 1} = 0
    have hs : MeasurableSet {w : ℝ | ¬ w ≤ 1} := measurableSet_Iic.compl
    rw [withDensity_apply _ hs]
    exact setLIntegral_eq_zero hs (fun x hx => betaPDF_eq_zero_of_one_le (lt_of_not_ge hx).le)
  rw [disk,Measure.map_map (by fun_prop) m]
  calc
    _ = ((betaMeasure a 1).prod phase).map Prod.fst := by
      apply Measure.map_congr
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := betaMeasure a 1) (ν := phase)).ae bound] with p hp
      change 1-Complex.normSq (fromPolar p) = p.1
      have h : p.1 ≤ 1 := hp
      simp [fromPolar,Complex.normSq_ofReal,← sq,Real.sq_sqrt (sub_nonneg.mpr h)]
    _ = _ := by simp

/-- For iid centered Gaussian recordings the full eccentricity law follows
from the distribution of the signed difference of the two column energies.
The reference phase has normalized Haar measure and is independent of the
beta variable. -/
theorem determinant_beta_of_scalar {T : ℕ} (hT : 3 ≤ T) {a : ℝ} (ha : 0 < a)
    (first : (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) =
      ((betaMeasure a 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re)) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
        (crossSum x 0 0 + crossSum x 1 1)^2) = betaMeasure a 1 := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have : IsProbabilityMeasure (disk a) := Measure.isProbabilityMeasure_map m.aemeasurable
  apply (determinant_law_of_contrast (by omega) (disk a) (disk_circular ha) _).trans (disk_radius ha)
  rw [first,disk,Measure.map_map Complex.measurable_re m]
  congr 1
  funext p
  simp [fromPolar,Complex.mul_re]

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PearsonPlane

theorem beta_in_unit {a b : ℝ} : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo 0 1 := by
  rw [ae_iff]
  have m : MeasurableSet {x : ℝ | x ∉ Ioo 0 1} := measurableSet_Ioo.compl
  change (volume.withDensity (betaPDF a b)) {x : ℝ | x ∉ Ioo 0 1} = 0
  rw [withDensity_apply _ m]
  apply setLIntegral_eq_zero m
  intro x hx
  change ¬(0 < x ∧ x < 1) at hx
  rw [betaPDF_eq,if_neg hx,ENNReal.ofReal_zero]
  rfl

private theorem beta_integral {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure b b) =
      (1/beta b b) * ∫ x in (0 : ℝ)..1, (x^(b-1)*(1-x)^(b-1))*f x := by
  have hb' := beta_pos hb hb
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul₀ (f := betaPDF b b)
    (by unfold betaPDF; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  have eq (x : ℝ) : (betaPDF b b x).toReal • f x =
      (Ioo (0 : ℝ) 1).indicator (fun x => (1/beta b b)*((x^(b-1)*(1-x)^(b-1))*f x)) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have nn := mul_nonneg (mul_nonneg (div_nonneg zero_le_one hb'.le) (Real.rpow_nonneg hx.1.le (b-1)))
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) (b-1))
      rw [indicator_of_mem hx,betaPDF_of_pos_lt_one hx.1 hx.2,ENNReal.toReal_ofReal nn]
      simp only [smul_eq_mul]
      ring
    · rw [indicator_of_notMem hx,betaPDF_eq,if_neg (show ¬(0 < x ∧ x < 1) from hx),
        ENNReal.ofReal_zero,ENNReal.toReal_zero,zero_smul]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioo,integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

theorem beta_stein {b : ℝ} (hb : 1 ≤ b) (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc' : Continuous f') :
    (∫ x, b*(1-2*x)*f x + x*(1-x)*f' x ∂betaMeasure b b) = 0 := by
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hn : 0 ≤ b-1 := sub_nonneg.mpr hb
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  let w (x : ℝ) := x^(b-1)*(1-x)^(b-1)
  let F (x : ℝ) := x^b*(1-x)^b*f x
  let D (x : ℝ) := w x*(b*(1-2*x)*f x + x*(1-x)*f' x)
  have shift {x : ℝ} (hx : 0 < x) : x^b = x^(b-1)*x := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have der (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (D x) x := by
    have hl := (hasDerivAt_id x).rpow_const (p := b) (Or.inr hb)
    have hr := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := b) (Or.inr hb)
    convert! (hl.mul hr).mul (hd x) using 1
    dsimp [D,w]
    rw [shift hx.1,shift (sub_pos.mpr hx.2)]
    ring
  have co : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
  have cd : Continuous D := by dsimp [D,w]; fun_prop (disch := positivity)
  have ii := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one co.continuousOn der
    (cd.intervalIntegrable 0 1)
  have hi : (∫ x in (0 : ℝ)..1, D x) = 0 := by simpa [F,Real.zero_rpow bp.ne'] using ii
  rw [beta_integral bp]
  change (1/beta b b)*(∫ x in (0 : ℝ)..1, D x) = 0
  rw [hi,mul_zero]

theorem symmetric_beta_mean {b : ℝ} (hb : 1 ≤ b) :
    (∫ x, 2*x-1 ∂betaMeasure b b) = 0 := by
  have h := beta_stein hb (fun _ => 1) (fun _ => 0) (fun x => hasDerivAt_const x 1) continuous_const
  simp only [mul_one,mul_zero,add_zero] at h
  have eq (x : ℝ) : b*(1-2*x) = (-b)*(2*x-1) := by ring
  simp_rw [eq,integral_const_mul] at h
  rcases mul_eq_zero.mp h with h|h
  · linarith
  · exact h

theorem symmetric_beta_moment {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    (2*b+k+1) * (∫ x, (2*x-1)^(k+2) ∂betaMeasure b b) =
      (k+1) * (∫ x, (2*x-1)^k ∂betaMeasure b b) := by
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have : IsProbabilityMeasure (betaMeasure b b) := isProbabilityMeasureBeta bp bp
  have hi (n : ℕ) : Integrable (fun x : ℝ => (2*x-1)^n) (betaMeasure b b) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [beta_in_unit (a := b) (b := b)] with x hx
    simp only [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (2*t-1)^(k+1)) ((k+1)*2*(2*x-1)^k) x := by
    convert! (((hasDerivAt_id x).const_mul 2).sub_const 1).pow (k+1) using 1 <;> simp [id_eq] <;> ring
  have h := beta_stein hb _ _ hd (by fun_prop)
  have eq (x : ℝ) :
      b*(1-2*x)*(2*x-1)^(k+1) + x*(1-x)*((k+1)*2*(2*x-1)^k) =
      (1/2:ℝ)*((k+1)*(2*x-1)^k-(2*b+k+1)*(2*x-1)^(k+2)) := by
    rw [pow_succ (2*x-1) (k+1),pow_succ (2*x-1) k]
    ring
  simp_rw [eq,integral_const_mul,integral_sub ((hi k).const_mul _) ((hi (k+2)).const_mul _),
    integral_const_mul] at h
  linarith

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace PearsonPlane

noncomputable local instance circleMeasurePhaseMoments : MeasurableSpace Circle := borel Circle
local instance circleBorelPhaseMoments : BorelSpace Circle := ⟨rfl⟩

noncomputable def phaseMoment (n : ℕ) : ℝ := ∫ u, (u : ℂ).re^n ∂phase

private theorem phase_average (n : ℕ) :
    2*Real.pi * phaseMoment n = ∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ n := by
  let f (x : ℝ) (u : Circle) : ℝ := (((Circle.exp x * u : Circle) : ℂ).re)^n
  have hf (x : ℝ) : (∫ u, f x u ∂phase) = phaseMoment n :=
    integral_mul_left_eq_self (μ := phase) (fun u : Circle => (u : ℂ).re^n) (Circle.exp x)
  have hh : Function.Periodic (fun x : ℝ => Real.cos x^n) (2*Real.pi) :=
    fun x => congrArg (fun y : ℝ => y^n) (Real.cos_periodic x)
  have hg (u : Circle) : (∫ x in (0:ℝ)..2*Real.pi, f x u) =
      ∫ x in (0:ℝ)..2*Real.pi, Real.cos x ^ n := by
    obtain ⟨θ,rfl⟩ := Circle.exp_surjective u
    have hv (x : ℝ) : f x (Circle.exp θ) = Real.cos (x+θ) ^ n := by
      change ((↑(Circle.exp x * Circle.exp θ) : ℂ).re)^n = _
      rw [← Circle.exp_add]
      simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add]
    simp_rw [hv]
    rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => Real.cos x ^ n) θ]
    simpa [add_comm] using hh.intervalIntegral_add_eq θ 0
  have bound (p : ℝ × Circle) : ‖f p.1 p.2‖ ≤ 1 := by
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  have hI : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc (0:ℝ) (2*Real.pi))).prod phase) := by
    rw [uIoc_of_le (by positivity)]
    apply Integrable.of_bound (by unfold f Function.uncurry; fun_prop) 1
    exact ae_of_all _ bound
  have h := intervalIntegral_integral_swap hI
  simpa only [hf, hg, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_const, probReal_univ, one_smul, one_mul] using h

theorem phaseMoment_base : phaseMoment 0 = 1 ∧ phaseMoment 1 = 0 := by
  constructor
  · simp [phaseMoment]
  · have h := phase_average 1
    simp at h
    nlinarith [Real.pi_pos]

theorem phaseMoment_step (n : ℕ) :
    ((n:ℝ)+2)*phaseMoment (n+2) = ((n:ℝ)+1)*phaseMoment n := by
  have h := integral_cos_pow (a := (0:ℝ)) (b := 2*Real.pi) n
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self, zero_div,zero_add,
    ←phase_average] at h
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn] at h
  linarith

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PearsonPlane

theorem beta_ae_openUnit (a b : ℝ) : ∀ᵐ w ∂betaMeasure a b, w ∈ Ioo (0:ℝ) 1 := by
  rw [ae_iff]
  change (volume.withDensity (betaPDF a b)) (Ioo (0:ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  apply setLIntegral_eq_zero measurableSet_Ioo.compl
  intro w hw
  have h : ¬(0<w ∧ w<1) := hw
  simp [betaPDF_eq, h]

noncomputable def radiusMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, Real.sqrt (1-x)^n ∂betaMeasure a 1

private theorem betaBochner (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, (betaPDF a b x).toReal * f x := by
  unfold betaMeasure
  apply integral_withDensity_eq_integral_toReal_smul
  · exact ENNReal.measurable_ofReal.comp (measurable_betaPDFReal _ _)
  · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top

private theorem radius_even {a : ℝ} (ha : 0<a) (k : ℕ) :
    radiusMoment a (2*k) = beta a ((k:ℝ)+1)/beta a 1 := by
  let B := beta a ((k:ℝ)+1) / beta a 1
  have hb1 := beta_pos ha zero_lt_one
  have hbk := beta_pos ha (show 0 < (k:ℝ)+1 by positivity)
  have key (w : ℝ) : (betaPDF a 1 w).toReal * (1-w)^k =
      B * (betaPDF a ((k:ℝ)+1) w).toReal := by
    by_cases h : 0 < w ∧ w < 1
    · simp only [betaPDF_of_pos_lt_one h.1 h.2, sub_self,Real.rpow_zero,
        mul_one,add_sub_cancel_right,Real.rpow_natCast]
      have hw := (Real.rpow_pos_of_pos h.1 (a-1)).le
      rw [ENNReal.toReal_ofReal (mul_nonneg (one_div_nonneg.mpr hb1.le) hw),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hbk.le) hw)
          (pow_nonneg (sub_nonneg.mpr h.2.le) k))]
      dsimp [B]
      field_simp
    · simp [betaPDF_eq,h]
  let := isProbabilityMeasureBeta ha (show 0<(k:ℝ)+1 by positivity)
  calc
    _ = ∫ w, (1-w)^k ∂betaMeasure a 1 := by
      apply integral_congr_ae
      filter_upwards [beta_ae_openUnit a 1] with w hw
      rw [pow_mul,Real.sq_sqrt (sub_nonneg.mpr hw.2.le)]
    _ = ∫ w, B * (betaPDF a ((k:ℝ)+1) w).toReal := by
      rw [betaBochner]
      exact integral_congr_ae (ae_of_all _ key)
    _ = B * ∫ w, (1:ℝ) ∂betaMeasure a ((k:ℝ)+1) := by
      rw [integral_const_mul, betaBochner]
      simp
    _ = _ := by simp [B]

theorem radiusMoment_zero {a : ℝ} (ha : 0<a) : radiusMoment a 0 = 1 := by
  let := isProbabilityMeasureBeta ha zero_lt_one
  simp [radiusMoment]

theorem radiusMoment_step {a : ℝ} (ha : 0<a) (k : ℕ) :
    (a+k+1)*radiusMoment a (2*(k+1)) = (k+1)*radiusMoment a (2*k) := by
  rw [radius_even ha, radius_even ha]
  push_cast
  simp only [beta]
  rw [Real.Gamma_add_one (by positivity : (k:ℝ)+1 ≠ 0),
      show a + ((k:ℝ)+1+1) = (a+((k:ℝ)+1))+1 by ring,
      Real.Gamma_add_one (by positivity : a + ((k:ℝ)+1) ≠ 0)]
  have hg := Real.Gamma_pos_of_pos (show 0 < a+((k:ℝ)+1) by positivity)
  have h := Real.Gamma_pos_of_pos ha
  have h' := Real.Gamma_pos_of_pos (show 0<a+1 by positivity)
  field_simp
  ring

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set

namespace PearsonPlane

noncomputable local instance circleMeasureDiskScalar : MeasurableSpace Circle := borel Circle
local instance circleBorelDiskScalar : BorelSpace Circle := ⟨rfl⟩

private theorem phase_odd (k : ℕ) : phaseMoment (2*k+1) = 0 := by
  induction k with
  | zero => simpa using phaseMoment_base.2
  | succ k ih =>
    have h := phaseMoment_step (2*k+1)
    rw [ih, mul_zero] at h
    have hp : ((2*k+1 : ℕ):ℝ)+2 ≠ 0 := by positivity
    have h' := (mul_eq_zero.mp h).resolve_left hp
    convert h' using 1
    congr 1

private theorem disk_moment_step {b : ℝ} (hb : 1≤b) (n : ℕ) :
    (2*b+n+1)*(radiusMoment (b-1/2) (n+2)*phaseMoment (n+2)) =
    (n+1)*(radiusMoment (b-1/2) n*phaseMoment n) := by
  have ha : 0<b-1/2 := by linarith
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n
  · subst n
    have hr := radiusMoment_step ha k
    rw [show 2*(k+1)=2*k+2 by omega] at hr
    have hp := phaseMoment_step (2*k)
    push_cast at hp ⊢
    linear_combination 2*phaseMoment (2*k+2)*hr + radiusMoment (b-1/2) (2*k)*hp
  · subst n
    rw [phase_odd,show 2*k+1+2=2*(k+1)+1 by omega,phase_odd]
    ring

theorem disk_scalar_of_recurrence {b : ℝ} (hb : 1≤b)
    (mean : (∫ x, 2*x-1 ∂betaMeasure b b) = 0)
    (step : ∀ k : ℕ, (2*b+k+1) * (∫ x, (2*x-1)^(k+2) ∂betaMeasure b b) =
      (k+1)*(∫ x, (2*x-1)^k ∂betaMeasure b b)) :
    (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
     ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re) := by
  have hb0 : 0<b := by linarith
  let a := b-1/2
  have ha : 0<a := by dsimp [a]; linarith
  let := isProbabilityMeasureBeta hb0 hb0
  let := isProbabilityMeasureBeta ha zero_lt_one
  change _ = ((betaMeasure a 1).prod phase).map _
  apply bounded_law_of_moments _ _ _ _ (by fun_prop) (by fun_prop)
  · filter_upwards [beta_ae_openUnit b b] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := betaMeasure a 1) (ν := phase)).ae
        (beta_ae_openUnit a 1)] with p hp
    have hp' : p.1 ∈ Ioo (0:ℝ) 1 := hp
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_one₀
    · apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by nlinarith [hp'.1]⟩
    · exact abs_nonneg _
    · exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  · intro n
    simp_rw [mul_pow]
    rw [integral_prod_mul (μ := betaMeasure a 1) (ν := phase)
      (fun w : ℝ => Real.sqrt (1-w)^n) (fun u : Circle => (u : ℂ).re^n)]
    change (∫ x, (2*x-1)^n ∂betaMeasure b b) = radiusMoment a n * phaseMoment n
    induction n using Nat.twoStepInduction with
    | zero => simp [radiusMoment_zero ha,phaseMoment_base.1]
    | one => simp [mean,phaseMoment_base.2]
    | more k ih _ =>
      have h := step k
      rw [ih] at h
      have hr := disk_moment_step hb k
      have ne : 2*b+k+1 ≠ 0 := by positivity
      exact mul_left_cancel₀ ne (h.trans hr.symm)

/-- The real projection of the circular disk reference is affine symmetric beta. -/
theorem disk_scalar {b : ℝ} (hb : 1≤b) :
    (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
     ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re) :=
  disk_scalar_of_recurrence hb (symmetric_beta_mean hb) (symmetric_beta_moment hb)

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710

namespace PearsonPlane

noncomputable local instance circleMeasureSampleEccentricity : MeasurableSpace Circle := borel Circle
local instance circleBorelSampleEccentricity : BorelSpace Circle := ⟨rfl⟩

theorem contrast_beta (n : ℕ) (hn : 0 < n) (ratio :
    let b := (n : ℝ)/2
    ((gammaMeasure b 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) = betaMeasure b b) :
    (Measure.pi (fun _ : Fin (n+1) => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
      (betaMeasure ((n:ℝ)/2) ((n:ℝ)/2)).map (fun x : ℝ => 2*x-1) := by
  let b := (n:ℝ)/2
  let G := gammaMeasure b 1
  have hb : 0 < b := by dsimp [b]; positivity
  have : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let E := (stdGaussian (Row n)).map energy
  let half (x : ℝ) := x/2
  let C (p : ℝ × ℝ) := (p.1-p.2)/(p.1+p.2)
  have hhalf : Measurable half := by unfold half; fun_prop
  have he : Measurable (energy (n := n)) := by unfold energy; fun_prop
  have : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map he.aemeasurable
  have hC : Measurable C := by unfold C; fun_prop
  have mp : E.map half = G := by
    rw [show E = _ from rfl,Measure.map_map hhalf he]
    exact half_energy_gamma n hn
  have hp : (E.prod E).map (Prod.map half half) = G.prod G := by
    rw [← Measure.map_prod_map _ _ hhalf hhalf,mp]
  have eq : C = C ∘ Prod.map half half := by
    funext p
    change (p.1-p.2)/(p.1+p.2) = (p.1/2-p.2/2)/(p.1/2+p.2/2)
    rw [← sub_div,← add_div]
    by_cases h : p.1+p.2=0
    · simp [h]
    · field_simp [h]
  rw [centered_contrast_law]
  change (E.prod E).map C = _
  rw [eq,← Measure.map_map hC (hhalf.prodMap hhalf),hp, ← ratio,
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  have pos := gamma_pos_ae b 1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := G) (ν := G)).ae pos,
    (Measure.quasiMeasurePreserving_snd (μ := G) (ν := G)).ae pos] with p h1 h2
  change (p.1-p.2)/(p.1+p.2) = 2*(p.1/(p.1+p.2))-1
  have h : p.1 + p.2 ≠ 0 := (add_pos h1 h2).ne'
  field_simp
  ring

theorem sampling_determinant (T : ℕ) (hT : 3 ≤ T)
    (diskScalar : ∀ {b : ℝ}, 1 ≤ b →
      (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
        ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re)) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0*crossSum x 1 1-(crossSum x 0 1)^2)/(crossSum x 0 0+crossSum x 1 1)^2) =
      betaMeasure (((T-2 : ℕ) : ℝ)/2) 1 := by
  cases T with
  | zero => omega
  | succ n =>
    have hn : 2 ≤ n := by omega
    have hp : 0 < n := by omega
    have b : 1 ≤ (n:ℝ)/2 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h : (((n+1-2 : ℕ) : ℝ)/2) = (n:ℝ)/2-1/2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n+1)]
      push_cast
      ring
    have hpos : 0 < (n:ℝ)/2-1/2 := by linarith
    rw [h]
    apply determinant_beta_of_scalar hT hpos
    exact (contrast_beta n hp (gamma_ratio (by positivity) (by positivity))).trans (diskScalar b)

end PearsonPlane
end

theorem PearsonComplete.sampling : OMA.R_mo_215710_R1_H1_R1.H1 := by
  intro T hT
  exact PearsonPlane.sampling_determinant T hT PearsonPlane.disk_scalar

theorem OMA.solution : type_of% @OMA.S_mo_215710.main :=
  OMA.R_mo_215710_R1.main (OMA.R_mo_215710_R1_H1_R1.main PearsonComplete.sampling PearsonComplete.geometry) PearsonComplete.marginal

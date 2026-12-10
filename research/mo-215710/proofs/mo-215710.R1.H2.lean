import OMAReductions.R_mo_215710_R1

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

theorem OMA.solution : OMA.R_mo_215710_R1.H2 := PearsonSample.marginal_normal_exponential

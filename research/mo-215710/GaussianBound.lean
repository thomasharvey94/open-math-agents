import SamplingTheorem
import NormalMoments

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

/-- A simultaneous finite-sample concentration inequality for the actual
Pearson estimator with only Gaussian marginals and independent rows. -/
theorem marginal_normal_chebyshev {n T : ℕ} (hT : 0 < T) (P : Measure (Row n))
    [IsProbabilityMeasure P] (hmarg : gaussianMarginals n P) {a : ℝ}
    (ha : 0 < a) (ha' : 2*a < 1) :
    (Measure.pi fun _ : Fin T => P).real (bad (popCorr P) (4*a/(1-2*a))) ≤
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)).card : ℝ) *
        (3/((T : ℝ)*a^2)) + n * (1/((T : ℝ)*a)) := by
  obtain ⟨zmean,hd,hr,hL,hp,prodVar,zvar⟩ := normal_row_facts P hmarg
  apply (iid_matrix_bound hT P zmean hd hr hL hp ha ha').trans
  apply add_le_add
  · apply (Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 ≤ p.2)) =>
        div_le_div_of_nonneg_right (prodVar p.1 p.2) (by positivity : 0 ≤ (T : ℝ)*a^2))).trans
    simp
  · simp [zvar]

end PearsonSample

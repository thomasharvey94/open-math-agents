import OMAStatements.S_mo_215710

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

import GaussianChernoff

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

import PearsonSample
import MeanTail

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PearsonSample

/-- A complete finite-sample bound in terms of single-record variances.
Inputs are iid rows from any standardized law whose coordinate products
have finite second moments. -/
theorem iid_matrix_bound {n T : ℕ} (hT : 0 < T) (P : Measure (Row n)) [IsProbabilityMeasure P]
    (hm : ∀ i : Fin n, ∫ z, z i ∂P = 0)
    (hd : ∀ i, popCorr P i i = 1) (hr : ∀ i j, |popCorr P i j| ≤ 1)
    (hL : ∀ i : Fin n, MemLp (fun z : Row n => z i) 2 P)
    (hprod : ∀ i j : Fin n, MemLp (fun z : Row n => z i*z j) 2 P)
    {a : ℝ} (ha : 0 < a) (ha' : 2*a < 1) :
    (Measure.pi fun _ : Fin T => P).real (bad (popCorr P) (4*a/(1-2*a))) ≤
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
      variance (fun z : Row n => z p.1 * z p.2) P / ((T : ℝ)*a^2)) +
    ∑ i : Fin n, variance (fun z : Row n => z i) P / ((T : ℝ)*a) := by
  apply (bad_bound hT _ (popCorr P) hd hr ha ha').trans
  apply add_le_add
  · apply Finset.sum_le_sum
    intro p _
    exact iid_mean_tail P _ (hprod p.1 p.2) hT ha
  · apply Finset.sum_le_sum
    intro i _
    simpa only [empiricalMean, hm i, sub_zero, Real.sq_sqrt ha.le] using
      iid_mean_tail P _ (hL i) hT (Real.sqrt_pos.mpr ha)

end PearsonSample

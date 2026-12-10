import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PearsonSample

/-- Finite-sample Chebyshev bound for the ordinary average of independent
observations of one square-integrable row statistic. -/
theorem iid_mean_tail {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (f : E → ℝ) (hf : MemLp f 2 P)
    {T : ℕ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    (Measure.pi fun _ : Fin T => P).real
      {x | a ≤ |(∑ i, f (x i)) / T - ∫ z, f z ∂P|} ≤
      variance f P / ((T : ℝ)*a^2) := by
  classical
  let Q := Measure.pi fun _ : Fin T => P
  let s : (Fin T → E) → ℝ := ∑ i : Fin T, fun x => f (x i)
  have hs (x) : s x = ∑ i, f (x i) := by simp [s]
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hm (i : Fin T) : MeasurePreserving (fun x : Fin T → E => x i) Q P :=
    measurePreserving_eval (fun _ : Fin T => P) i
  have h2 : MemLp s 2 Q := memLp_finsetSum' _ fun i _ => hf.comp_measurePreserving (hm i)
  have hvar : variance s Q = (T : ℝ) * variance f P := by
    simpa only [s, Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using (variance_sum_pi (X := fun _ : Fin T => f) (fun _ => hf))
  have hmean (i : Fin T) : (∫ x, f (x i) ∂Q) = ∫ z, f z ∂P := by
    have heq := (hm i).map_eq
    rw [← heq, integral_map (hm i).measurable.aemeasurable]
    rw [heq]
    exact hf.aestronglyMeasurable
  have hsmean : (∫ x, s x ∂Q) = (T : ℝ)*(∫ z, f z ∂P) := by
    simp only [hs]
    rw [integral_finsetSum (f := fun i (x : Fin T → E) => f (x i)) Finset.univ (fun i _ =>
      (hf.comp_measurePreserving (hm i)).integrable (by norm_num))]
    simp [hmean]
  have h := meas_ge_le_variance_div_sq h2 (mul_pos ht ha)
  rw [hsmean, hvar] at h
  have hevents : {x : Fin T → E | a ≤ |(∑ i, f (x i)) / T - ∫ z, f z ∂P|} =
      {x | (T : ℝ)*a ≤ |s x-(T : ℝ)*(∫ z, f z ∂P)|} := by
    ext x
    simp only [Set.mem_ofPred_eq, hs]
    rw [div_sub' ht.ne', abs_div, abs_of_pos ht, le_div_iff₀ ht]
    simpa only [mul_comm]
  rw [hevents]
  change (Q _).toReal ≤ _
  have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg ht.le (variance_nonneg _ _)) (sq_nonneg _))] at hr
  convert hr using 1
  field_simp

end PearsonSample

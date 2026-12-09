import Scan

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_360554

/-- A positive change of time unit carries the uniform arrival law to the
uniform arrival law on the scaled horizon. -/
theorem timeLaw_scale (T d : ℝ) (hT : 0 ≤ T) (hd : 0 < d) :
    (timeLaw T).map (· * d) = timeLaw (T*d) := by
  have pre : (· * d) ⁻¹' Icc 0 (T*d) = Icc 0 T := by
    ext x
    simp only [mem_preimage, mem_Icc, mul_le_mul_iff_left₀ hd, mul_nonneg_iff_of_pos_right hd]
  unfold timeLaw
  have hm : Measurable (fun x : ℝ => x * d) := by fun_prop
  rw [Measure.map_smul, ← pre, ← Measure.restrict_map (μ := volume) hm
    (measurableSet_Icc (a := 0) (b := T*d)),
    Real.map_volume_mul_right hd.ne', Measure.restrict_smul, smul_smul, abs_of_pos (inv_pos.mpr hd),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hT), mul_inv, mul_comm T⁻¹]

theorem sampleLaw_scale (T d : ℝ) (hT : 0 ≤ T) (hd : 0 < d) (k : ℕ) :
    (sampleLaw T k).map (fun x i => x i * d) = sampleLaw (T*d) k := by
  let _ : IsFiniteMeasure (timeLaw (T*d)) := by
    unfold timeLaw
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure ((timeLaw T).map (· * d)) := by
    rw [timeLaw_scale T d hT hd]
    infer_instance
  unfold sampleLaw
  rw [Measure.pi_map_pi (f := fun (_ : Fin k) => (· * d))
    (fun _ => (measurable_id.mul_const d).aemeasurable)]
  simp_rw [timeLaw_scale T d hT hd]

end OMA.S_mo_360554

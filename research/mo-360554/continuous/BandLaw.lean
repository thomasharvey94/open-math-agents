import PhaseLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_360554.BandLaw

private theorem timeLaw_one :
    timeLaw 1 = (volume : Measure ℝ).restrict (Icc 0 1) := by
  simp [timeLaw]

local instance : IsProbabilityMeasure (timeLaw 1) := by
  constructor
  rw [timeLaw_one, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private theorem timeLaw_Icc_le (a b : ℝ) :
    timeLaw 1 (Icc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [timeLaw_one, ← Real.volume_Icc]
  exact Measure.restrict_apply_le _ _

private theorem eval_map (k : ℕ) (i : Fin k) :
    (sampleLaw 1 k).map (fun x => x i) = timeLaw 1 :=
  (measurePreserving_eval (fun _ : Fin k => timeLaw 1) i).map_eq

/-- A single uniform coordinate has probability at most the interval length. -/
theorem eval_band (k : ℕ) (i : Fin k) (a b : ℝ) :
    sampleLaw 1 k {x | a ≤ x i ∧ x i ≤ b} ≤ ENNReal.ofReal (b - a) := by
  change sampleLaw 1 k ((fun x => x i) ⁻¹' Icc a b) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc, eval_map]
  exact timeLaw_Icc_le a b

/-- Reversing a uniform coordinate gives the same interval-length bound. -/
theorem one_sub_band (k : ℕ) (i : Fin k) (a b : ℝ) :
    sampleLaw 1 k {x | a ≤ 1 - x i ∧ 1 - x i ≤ b} ≤ ENNReal.ofReal (b - a) := by
  have hset : {x : Fin k → ℝ | a ≤ 1 - x i ∧ 1 - x i ≤ b} =
      {x | 1 - b ≤ x i ∧ x i ≤ 1 - a} := by
    ext x
    change (a ≤ 1 - x i ∧ 1 - x i ≤ b) ↔ (1 - b ≤ x i ∧ x i ≤ 1 - a)
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset]
  have h := eval_band k i (1 - b) (1 - a)
  rwa [show (1 - a) - (1 - b) = b - a by ring] at h

private theorem pair_map (k : ℕ) (i j : Fin k) (hij : i ≠ j) :
    (sampleLaw 1 k).map (fun x => (x i, x j)) = (timeLaw 1).prod (timeLaw 1) := by
  let _ := unit_phase_probability k
  have hind : iIndepFun (fun (i : Fin k) (x : Fin k → ℝ) => x i) (sampleLaw 1 k) := by
    exact iIndepFun_pi (μ := fun _ : Fin k => timeLaw 1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    eval_map, eval_map]

/-- The difference of two independent uniform coordinates has probability at
most the interval length. On the diagonal a strictly positive band is empty. -/
theorem sub_band (k : ℕ) (i j : Fin k) (a b : ℝ) (ha : 0 < a) :
    sampleLaw 1 k {x | a ≤ x i - x j ∧ x i - x j ≤ b} ≤ ENNReal.ofReal (b - a) := by
  by_cases hij : i = j
  · subst j
    simp [not_le.mpr ha]
  let s : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Icc a b
  have hs : MeasurableSet s :=
    (measurable_snd.sub measurable_fst) measurableSet_Icc
  change sampleLaw 1 k ((fun x => (x j, x i)) ⁻¹' s) ≤ _
  rw [← Measure.map_apply ((measurable_pi_apply j).prodMk (measurable_pi_apply i)) hs,
    pair_map k j i (Ne.symm hij), Measure.prod_apply hs]
  have hsection (y : ℝ) : Prod.mk y ⁻¹' s = Icc (a + y) (b + y) := by
    ext z
    change (a ≤ z - y ∧ z - y ≤ b) ↔ (a + y ≤ z ∧ z ≤ b + y)
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩
  calc
    (∫⁻ y, timeLaw 1 (Prod.mk y ⁻¹' s) ∂timeLaw 1)
        ≤ ∫⁻ _, ENNReal.ofReal (b - a) ∂timeLaw 1 := by
      apply lintegral_mono
      intro y
      change timeLaw 1 (Prod.mk y ⁻¹' s) ≤ ENNReal.ofReal (b - a)
      rw [hsection]
      have h := timeLaw_Icc_le (a + y) (b + y)
      rwa [show (b + y) - (a + y) = b - a by ring] at h
    _ = ENNReal.ofReal (b - a) := by simp

#print axioms eval_band
#print axioms one_sub_band
#print axioms sub_band

end OMA.S_mo_360554.BandLaw

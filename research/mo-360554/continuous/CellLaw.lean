import Scan

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace OMA.S_mo_360554

private theorem timeLaw_one_eq_restrict :
    timeLaw 1 = volume.restrict (Ico (0 : ℝ) 1) := by
  rw [restrict_Ico_eq_restrict_Icc]
  simp [timeLaw]

private theorem map_timeLaw_one_add (a : ℝ) :
    (timeLaw 1).map (a + ·) = volume.restrict (Ico a (a + 1)) := by
  have hpre : (a + ·) ⁻¹' Ico a (a + 1) = Ico 0 1 := by
    ext u
    simp only [mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₀, h₁⟩
      exact ⟨by linarith, by linarith⟩
  rw [timeLaw_one_eq_restrict, ← hpre]
  exact ((measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    measurableSet_Ico).map_eq

private theorem restrict_nat_Ico (H : ℕ) :
    (volume : Measure ℝ).restrict (Ico 0 (H : ℝ)) =
      ∑ c : Fin H, volume.restrict (Ico (c.val : ℝ) ((c.val : ℝ) + 1)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [← ih, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by positivity) (by linarith)]

/-- The uniform time law on an integer-length interval is a uniform mixture of
unit-interval translates. -/
theorem timeLaw_cell_decomposition (H : ℕ) :
    timeLaw (H : ℝ) = (ENNReal.ofReal ((H : ℝ)⁻¹)) •
      Measure.sum (fun c : Fin H => (timeLaw 1).map ((c.val : ℝ) + ·)) := by
  change (ENNReal.ofReal ((H : ℝ)⁻¹)) • volume.restrict (Icc 0 (H : ℝ)) = _
  rw [← restrict_Ico_eq_restrict_Icc, restrict_nat_Ico, Measure.sum_fintype]
  simp_rw [map_timeLaw_one_add]

private theorem isFiniteMeasure_timeLaw (T : ℝ) : IsFiniteMeasure (timeLaw T) := by
  unfold timeLaw
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem measurable_cell_add {H k : ℕ} (c : Fin k → Fin H) :
    Measurable (fun (u : Fin k → ℝ) i => ((c i).val : ℝ) + u i) :=
  measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply i)

/-- Conditional on the cell assignments, the sample has independent uniform phases. -/
theorem sampleLaw_eq_sum_cell_maps {H : ℕ} (_hH : 0 < H) (k : ℕ) :
    sampleLaw (H : ℝ) k = (ENNReal.ofReal ((H : ℝ)⁻¹)) ^ k •
      Measure.sum (fun c : Fin k → Fin H =>
        (sampleLaw 1 k).map (fun u i => ((c i).val : ℝ) + u i)) := by
  classical
  have : IsFiniteMeasure (timeLaw (H : ℝ)) := isFiniteMeasure_timeLaw _
  have : IsFiniteMeasure (timeLaw 1) := isFiniteMeasure_timeLaw _
  unfold sampleLaw
  apply Measure.pi_eq
  intro s hs
  have hbox (c : Fin k → Fin H) :
      ((Measure.pi (fun _ : Fin k => timeLaw 1)).map
        (fun (u : Fin k → ℝ) i => ((c i).val : ℝ) + u i)) (univ.pi s) =
          ∏ i : Fin k, ((timeLaw 1).map (((c i).val : ℝ) + ·)) (s i) := by
    rw [Measure.map_apply (measurable_cell_add c) (MeasurableSet.univ_pi hs)]
    change Measure.pi (fun _ : Fin k => timeLaw 1)
      (univ.pi (fun i => (((c i).val : ℝ) + ·) ⁻¹' s i)) = _
    rw [Measure.pi_pi]
    apply Finset.prod_congr rfl
    intro i _
    have hf : Measurable (fun x : ℝ => ((c i).val : ℝ) + x) :=
      measurable_const.add measurable_id
    exact (Measure.map_apply hf (hs i)).symm
  have hcell (i : Fin k) : timeLaw (H : ℝ) (s i) =
      ENNReal.ofReal ((H : ℝ)⁻¹) *
        ∑ c : Fin H, ((timeLaw 1).map ((c.val : ℝ) + ·)) (s i) := by
    rw [timeLaw_cell_decomposition H, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ (hs i), tsum_fintype]
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ (MeasurableSet.univ_pi hs),
    tsum_fintype]
  simp_rw [hbox, hcell, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Fintype.prod_sum]

/-- The explicit finite cell average for any measurable sample event. -/
theorem sampleLaw_cell_decomposition {H : ℕ} (hH : 0 < H) (k : ℕ)
    (s : Set (Fin k → ℝ)) (hs : MeasurableSet s) :
    sampleLaw (H : ℝ) k s = (ENNReal.ofReal ((H : ℝ)⁻¹)) ^ k *
      ∑ c : Fin k → Fin H, sampleLaw 1 k {u | (fun i => ((c i).val : ℝ) + u i) ∈ s} := by
  rw [sampleLaw_eq_sum_cell_maps hH, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hs, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact Measure.map_apply (measurable_cell_add c) hs

/-- The uniform distribution on the `H` possible cell indices. -/
noncomputable def uniformCellLaw (H : ℕ) : Measure (Fin H) :=
  (ENNReal.ofReal ((H : ℝ)⁻¹)) • Measure.sum (fun c : Fin H => Measure.dirac c)

/-- The uniform distribution on all equally weighted vectors of cell indices. -/
noncomputable def uniformCellAssignmentLaw (H k : ℕ) : Measure (Fin k → Fin H) :=
  (ENNReal.ofReal ((H : ℝ)⁻¹)) ^ k •
    Measure.sum (fun c : Fin k → Fin H => Measure.dirac c)

private theorem sum_dirac_univ {A : Type*} [Fintype A] [MeasurableSpace A] :
    (Measure.sum (fun a : A => Measure.dirac a)) univ = (Fintype.card A : ℝ≥0∞) := by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp

private theorem cellWeight_mul_card {H : ℕ} (hH : 0 < H) :
    ENNReal.ofReal ((H : ℝ)⁻¹) * (H : ℝ≥0∞) = 1 := by
  have hreal : 0 < (H : ℝ) := by exact_mod_cast hH
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hreal.le),
    inv_mul_cancel₀ hreal.ne', ENNReal.ofReal_one]

theorem uniformCellLaw_isProbabilityMeasure {H : ℕ} (hH : 0 < H) :
    IsProbabilityMeasure (uniformCellLaw H) := by
  refine ⟨?_⟩
  rw [uniformCellLaw, Measure.smul_apply, smul_eq_mul, sum_dirac_univ, Fintype.card_fin]
  exact cellWeight_mul_card hH

theorem uniformCellAssignmentLaw_isProbabilityMeasure {H : ℕ} (hH : 0 < H) (k : ℕ) :
    IsProbabilityMeasure (uniformCellAssignmentLaw H k) := by
  refine ⟨?_⟩
  rw [uniformCellAssignmentLaw, Measure.smul_apply, smul_eq_mul, sum_dirac_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow,
    cellWeight_mul_card hH, one_pow]

theorem uniformCellAssignmentLaw_apply_singleton {H k : ℕ} (c : Fin k → Fin H) :
    uniformCellAssignmentLaw H k {c} = (ENNReal.ofReal ((H : ℝ)⁻¹)) ^ k := by
  classical
  rw [uniformCellAssignmentLaw, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ (measurableSet_singleton c), tsum_fintype]
  simp [Set.indicator_apply]

private theorem map_prod_dirac_sum {C X Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [SFinite μ] (w : ℝ≥0∞)
    {f : C × X → Y} (hf : Measurable f) :
    (((w • Measure.sum (fun c : C => Measure.dirac c)).prod μ).map f) =
      w • Measure.sum (fun c : C => μ.map (fun x => f (c, x))) := by
  rw [Measure.prod_smul_left, Measure.prod_sum_left, Measure.map_smul,
    Measure.map_sum hf.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext c
  rw [Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- A uniform cell index and an independent unit-interval phase push forward to
the uniform arrival-time law. -/
theorem timeLaw_eq_map_uniform_cells (H : ℕ) :
    timeLaw (H : ℝ) = ((uniformCellLaw H).prod (timeLaw 1)).map
      (fun p => (p.1.val : ℝ) + p.2) := by
  have : IsFiniteMeasure (timeLaw 1) := isFiniteMeasure_timeLaw _
  have hc : Measurable (fun c : Fin H => (c.val : ℝ)) := measurable_of_countable _
  have hf : Measurable (fun (p : Fin H × ℝ) => (p.1.val : ℝ) + p.2) :=
    (hc.comp measurable_fst).add measurable_snd
  rw [uniformCellLaw, map_prod_dirac_sum _ hf]
  exact timeLaw_cell_decomposition H

/-- A uniform cell vector and an independent vector of i.i.d. phases push forward
to the sample law on the full horizon. -/
theorem sampleLaw_eq_map_uniform_cells {H : ℕ} (hH : 0 < H) (k : ℕ) :
    sampleLaw (H : ℝ) k = ((uniformCellAssignmentLaw H k).prod (sampleLaw 1 k)).map
      (fun p i => ((p.1 i).val : ℝ) + p.2 i) := by
  have : IsFiniteMeasure (timeLaw 1) := isFiniteMeasure_timeLaw _
  have : IsFiniteMeasure (sampleLaw 1 k) := by unfold sampleLaw; infer_instance
  have hc : Measurable (fun c : Fin H => (c.val : ℝ)) := measurable_of_countable _
  have hf : Measurable (fun (p : (Fin k → Fin H) × (Fin k → ℝ)) i =>
      ((p.1 i).val : ℝ) + p.2 i) :=
    measurable_pi_lambda _ fun i =>
      (hc.comp ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)
  rw [uniformCellAssignmentLaw, map_prod_dirac_sum _ hf]
  exact sampleLaw_eq_sum_cell_maps hH k

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.sampleLaw_eq_map_uniform_cells
#print axioms OMA.S_mo_360554.sampleLaw_cell_decomposition

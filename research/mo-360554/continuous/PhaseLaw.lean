import Scan

open MeasureTheory Set
open scoped ENNReal Classical

namespace OMA.S_mo_360554

theorem unit_phase_cube (k : ℕ) :
    sampleLaw 1 k = (volume : Measure (Fin k → ℝ)).restrict
      (univ.pi (fun _ => Icc (0 : ℝ) 1)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  simp [sampleLaw, timeLaw]

theorem unit_phase_probability (k : ℕ) : IsProbabilityMeasure (sampleLaw 1 k) := by
  constructor
  rw [unit_phase_cube, Measure.restrict_apply_univ, volume_pi_pi]
  simp

theorem ae_open_phases (k : ℕ) :
    ∀ᵐ u ∂sampleLaw 1 k, ∀ i, 0 < u i ∧ u i < 1 := by
  rw [unit_phase_cube]
  have h : (univ.pi (fun _ : Fin k => Ioo (0 : ℝ) 1)) =ᵐ[volume]
      (univ.pi (fun _ : Fin k => Icc (0 : ℝ) 1)) :=
    Measure.pi_Ioo_ae_eq_pi_Icc (f := fun _ => 0) (g := fun _ => 1)
  rw [← Measure.restrict_congr_set h]
  exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mono
    (fun u hu i => hu i (mem_univ i))

theorem ae_injective_phases (k : ℕ) :
    ∀ᵐ u ∂sampleLaw 1 k, Function.Injective u := by
  rw [unit_phase_cube]
  apply ae_restrict_of_ae
  have off (i j : Fin k) (hij : i ≠ j) :
      ∀ᵐ u ∂(volume : Measure (Fin k → ℝ)), u i ≠ u j := by
    let d : Submodule ℝ (Fin k → ℝ) :=
      { carrier := {u | u i = u j}
        zero_mem' := rfl
        add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
        smul_mem' := fun a _ hx => congrArg (a • ·) hx }
    have ne_top : d ≠ ⊤ := by
      intro htop
      have h : (fun z : Fin k => if z = i then (1 : ℝ) else 0) ∈ d := by
        rw [htop]
        exact Submodule.mem_top
      change (if i = i then (1 : ℝ) else 0) = (if j = i then 1 else 0) at h
      simp [hij.symm] at h
    exact compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume d ne_top)
  have pair : ∀ᵐ u ∂(volume : Measure (Fin k → ℝ)),
      ∀ i j : Fin k, i ≠ j → u i ≠ u j := by
    refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
    by_cases h : i = j
    · simp [h]
    · exact (off i j h).mono (fun _ hne _ => hne)
  exact pair.mono fun _ h _ _ eq => by_contra (fun ne => h _ _ ne eq)

/-- Summing the probabilities of finitely many events counts their multiplicity
under the integral. Here almost every point belongs to exactly m events. -/
theorem sum_event_measures_of_ae_card {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (m : ℕ) (hm : ∀ᵐ x ∂μ, (Finset.univ.filter (fun i => x ∈ s i)).card = m) :
    ∑ i, μ (s i) = (m : ℝ≥0∞) := by
  calc
    ∑ i, μ (s i) = ∑ i, ∫⁻ x, (s i).indicator 1 x ∂μ :=
      Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hs i)).symm
    _ = ∫⁻ x, ∑ i, (s i).indicator 1 x ∂μ :=
      (lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hs i))).symm
    _ = ∫⁻ _, (m : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hm] with x hx
      simpa [Set.indicator_apply, Finset.sum_boole] using congrArg (Nat.cast : ℕ → ℝ≥0∞) hx
    _ = m := by simp

end OMA.S_mo_360554

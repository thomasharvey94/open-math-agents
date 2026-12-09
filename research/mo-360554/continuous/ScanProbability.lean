import PhaseLaw
import CellLaw
import WordCount

open MeasureTheory
open scoped ENNReal Classical

namespace OMA.S_mo_360554

/-- Conditional on k independent uniform arrivals on [0,H], the probability
of reaching exactly n in a moving window of integer width W is a finite word
count. The canonical phases are (i+1)/(k+1). -/
theorem conditional_scan_probability (H W n k : ℕ) (hH : 0 < H) :
    sampleLaw (H : ℝ) k {x | window (H : ℝ) (W : ℝ) n k x} =
      ((WordCount.hitWords H W n k WordCount.canonical).card : ℝ≥0∞) / (H : ℝ≥0∞)^k := by
  let s (c : Fin k → Fin H) : Set (Fin k → ℝ) :=
    {u | window (H : ℝ) (W : ℝ) n k (fun i => ((c i).val : ℝ) + u i)}
  have hs (c : Fin k → Fin H) : MeasurableSet (s c) := by
    exact (measurableSet_window H W n k).preimage
      (show Measurable (fun u : Fin k → ℝ => fun i => ((c i).val : ℝ) + u i) by fun_prop)
  have hm : ∀ᵐ u ∂sampleLaw 1 k, (Finset.univ.filter (fun c => u ∈ s c)).card =
      (WordCount.hitWords H W n k WordCount.canonical).card := by
    filter_upwards [ae_open_phases k, ae_injective_phases k] with u hu hne
    exact WordCount.card_eq_canonical H W n k u hu hne
  let _ := unit_phase_probability k
  have hsum := sum_event_measures_of_ae_card (sampleLaw 1 k) s hs _ hm
  rw [sampleLaw_cell_decomposition hH _ _ (measurableSet_window H W n k)]
  change _ * (∑ c, sampleLaw 1 k (s c)) = _
  rw [hsum, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hH), ENNReal.ofReal_natCast,
    ENNReal.div_eq_inv_mul, ENNReal.inv_pow]

#print axioms conditional_scan_probability

end OMA.S_mo_360554

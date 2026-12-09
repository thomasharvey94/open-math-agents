import IntegerScan
import ScaleLaw
import ScanProbability

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_360554

/-- The conditional probability is invariant under any positive change of unit. -/
theorem conditional_scan_scale (T W d : ℝ) (hT : 0 ≤ T) (hd : 0 < d) (n k : ℕ) :
    sampleLaw (T*d) k {x | window (T*d) (W*d) n k x} =
      sampleLaw T k {x | window T W n k x} := by
  rw [← sampleLaw_scale T d hT hd k, Measure.map_apply (by fun_prop)
    (measurableSet_window (T*d) (W*d) n k)]
  congr 1
  ext x
  exact IntegerScan.scale_window T W d hd n k x

/-- Exact conditional scan probability for any commensurable horizon and width. -/
theorem conditional_scan_probability_scaled (H W n k : ℕ) (hH : 0 < H) (d : ℝ) (hd : 0 < d) :
    sampleLaw ((H:ℝ)*d) k {x | window ((H:ℝ)*d) ((W:ℝ)*d) n k x} =
      ((WordCount.hitWords H W n k WordCount.canonical).card : ℝ≥0∞) / (H : ℝ≥0∞)^k := by
  rw [conditional_scan_scale _ _ d (Nat.cast_nonneg H) hd n k,
    conditional_scan_probability H W n k hH]

#print axioms conditional_scan_probability_scaled

end OMA.S_mo_360554

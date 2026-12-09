import ScaleProbability

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_360554

theorem IntegerScan.good_le (H W n k : ℕ) : IntegerScan.good H W n k ≤ H^k := by
  unfold IntegerScan.good
  simpa using Finset.card_filter_le Finset.univ
    (fun c : Fin k → Fin H => IntegerScan.wordHit H W n k c = true)

theorem canonical_card (H W n k : ℕ) :
    (WordCount.hitWords H W n k WordCount.canonical).card = IntegerScan.good H W n k := by
  classical
  unfold IntegerScan.good
  congr 1
  ext c
  simp only [WordCount.mem_hitWords, Finset.mem_filter, Finset.mem_univ, true_and,
    IntegerScan.wordHit_iff, WordCount.canonical]

/-- Kernel-checked probability of a continuous scan, as an executable finite count. -/
theorem executable_conditional_probability (H W n k : ℕ) (hH : 0 < H) (d : ℝ) (hd : 0 < d) :
    sampleLaw ((H:ℝ)*d) k {x | window ((H:ℝ)*d) ((W:ℝ)*d) n k x} =
      (IntegerScan.good H W n k : ℝ≥0∞) / (H : ℝ≥0∞)^k := by
  rw [conditional_scan_probability_scaled H W n k hH d hd, canonical_card]

/-- Exact Poisson scan series. Every coefficient is an integer obtained by a finite algorithm. -/
theorem scan_probability_series (r : ℝ≥0) (H W n : ℕ) (hH : 0 < H) (hW : 0 < W)
    (d : ℝ) (hd : 0 < d) :
    scanMeasure r ((H:ℝ)*d) (scanEvent ((H:ℝ)*d) ((W:ℝ)*d) n) =
      ∑' k : ℕ, weight r ((H:ℝ)*d) k *
        ((IntegerScan.good H W n k : ℝ≥0∞) / (H:ℝ≥0∞)^k) := by
  rw [main r _ _ n (by positivity) (by positivity)]
  apply tsum_congr
  intro k
  rw [executable_conditional_probability H W n k hH d hd]

theorem conditional_three_cells :
    sampleLaw 3 2 {x | window 3 1 2 2 x} = 5/9 := by
  have h := executable_conditional_probability 3 1 2 2 (by decide) 1 (by norm_num)
  norm_num [IntegerScan.three_cells] at h ⊢
  exact h

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.scan_probability_series
#print axioms OMA.S_mo_360554.conditional_three_cells

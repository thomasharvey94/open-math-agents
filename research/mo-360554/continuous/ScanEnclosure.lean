import PoissonTruncation
import ExecutableProbability

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace OMA.S_mo_360554

/-- The conditional hit probability obtained by counting successful integer cell words. -/
noncomputable def scanHitCoefficient (H W n k : ℕ) : ℝ :=
  (IntegerScan.good H W n k : ℝ) / (H : ℝ) ^ k

private theorem scanHitCoefficient_nonneg (H W n k : ℕ) :
    0 ≤ scanHitCoefficient H W n k := by
  unfold scanHitCoefficient
  positivity

private theorem scanHitCoefficient_le_one {H : ℕ} (hH : 0 < H) (W n k : ℕ) :
    scanHitCoefficient H W n k ≤ 1 := by
  have hden : 0 < (H : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hH) _
  apply (div_le_one hden).2
  exact_mod_cast IntegerScan.good_le H W n k

private theorem ofReal_scanHitCoefficient {H : ℕ} (hH : 0 < H) (W n k : ℕ) :
    ENNReal.ofReal (scanHitCoefficient H W n k) =
      (IntegerScan.good H W n k : ℝ≥0∞) / (H : ℝ≥0∞) ^ k := by
  have hden : 0 < (H : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hH) _
  rw [scanHitCoefficient, ENNReal.ofReal_div_of_pos hden,
    ENNReal.ofReal_pow (Nat.cast_nonneg H)]
  simp

/-- The exact continuous-scan probability as a summable real series of executable
integer-word coefficients with their Poisson weights. -/
theorem scan_probability_eq_real_series (r : ℝ≥0) (H W n : ℕ)
    (hH : 0 < H) (hW : 0 < W) (d : ℝ) (hd : 0 < d) :
    scanMeasure r ((H : ℝ) * d) (scanEvent ((H : ℝ) * d) ((W : ℝ) * d) n) =
      ENNReal.ofReal (PoissonTruncation.weightedProbability
        ((r : ℝ) * ((H : ℝ) * d)) (scanHitCoefficient H W n)) := by
  let μ := (r : ℝ) * ((H : ℝ) * d)
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hterm (k : ℕ) : 0 ≤ Real.exp (-μ) *
      (PoissonTruncation.weight μ k * scanHitCoefficient H W n k) := by
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg
      (by unfold PoissonTruncation.weight; positivity) (scanHitCoefficient_nonneg H W n k))
  have hsum := PoissonTruncation.summable_weightedProbability hμ
    (scanHitCoefficient_nonneg H W n) (scanHitCoefficient_le_one hH W n)
  change _ = ENNReal.ofReal (PoissonTruncation.weightedProbability μ (scanHitCoefficient H W n))
  rw [scan_probability_series r H W n hH hW d hd, PoissonTruncation.weightedProbability,
    ENNReal.ofReal_tsum_of_nonneg hterm hsum]
  apply tsum_congr
  intro k
  rw [← ofReal_scanHitCoefficient hH W n k, weight]
  have hleft : 0 ≤ Real.exp (-(r : ℝ) * ((H : ℝ) * d)) *
      ((r : ℝ) * ((H : ℝ) * d)) ^ k / (k.factorial : ℝ) := by positivity
  rw [← ENNReal.ofReal_mul hleft]
  congr 1
  simp only [PoissonTruncation.weight, μ, neg_mul]
  ring

/-- A certified finite enclosure for the actual scan measure on any commensurable
horizon and window, using only executable integer cell counts for the coefficients. -/
theorem scan_probability_enclosure (r : ℝ≥0) (H W n : ℕ) (hH : 0 < H) (hW : 0 < W)
    (d : ℝ) (hd : 0 < d) (M : ℕ) (hM : (r : ℝ) * ((H : ℝ) * d) < (M : ℝ) + 2) :
    let μ := (r : ℝ) * ((H : ℝ) * d)
    let S := PoissonTruncation.prefixMass μ M
    let A := PoissonTruncation.prefixHit μ (scanHitCoefficient H W n) M
    let B := PoissonTruncation.tailBound μ M
    let P := scanMeasure r ((H : ℝ) * d) (scanEvent ((H : ℝ) * d) ((W : ℝ) * d) n)
    ENNReal.ofReal (A / (S + B)) ≤ P ∧ P ≤ ENNReal.ofReal ((A + B) / (S + B)) := by
  dsimp only
  rw [scan_probability_eq_real_series r H W n hH hW d hd]
  obtain ⟨hl, hu⟩ := PoissonTruncation.probability_interval (by positivity)
    (scanHitCoefficient H W n) (scanHitCoefficient_nonneg H W n)
    (scanHitCoefficient_le_one hH W n) M hM
  exact ⟨ENNReal.ofReal_le_ofReal hl, ENNReal.ofReal_le_ofReal hu⟩

/-- Compute the enclosure endpoints by finite rational arithmetic and integer-word counts. -/
def scanProbabilityRationalBounds (μ : ℚ) (H W n M : ℕ) : ℚ × ℚ :=
  let w (k : ℕ) := μ ^ k / (k.factorial : ℚ)
  let S := ∑ k ∈ Finset.range (M + 1), w k
  let A := ∑ k ∈ Finset.range (M + 1), w k * ((IntegerScan.good H W n k : ℚ) / (H : ℚ) ^ k)
  let B := w (M + 1) / (1 - μ / ((M : ℚ) + 2))
  (A / (S + B), (A + B) / (S + B))

/-- The executable rational bounds enclose the continuous-scan measure when the
given rational mean agrees with the process mean. -/
theorem scan_probability_rational_enclosure (r : ℝ≥0) (H W n : ℕ) (hH : 0 < H) (hW : 0 < W)
    (d : ℝ) (hd : 0 < d) (μ : ℚ) (hμ : (μ : ℝ) = (r : ℝ) * ((H : ℝ) * d))
    (M : ℕ) (hM : μ < (M : ℚ) + 2) :
    let bounds := scanProbabilityRationalBounds μ H W n M
    let P := scanMeasure r ((H : ℝ) * d) (scanEvent ((H : ℝ) * d) ((W : ℝ) * d) n)
    ENNReal.ofReal (bounds.1 : ℝ) ≤ P ∧ P ≤ ENNReal.ofReal (bounds.2 : ℝ) := by
  have hM' : (r : ℝ) * ((H : ℝ) * d) < (M : ℝ) + 2 := by
    rw [← hμ]
    exact_mod_cast hM
  have h := scan_probability_enclosure r H W n hH hW d hd M hM'
  dsimp only at h ⊢
  rw [← hμ] at h
  simpa [scanProbabilityRationalBounds, PoissonTruncation.prefixMass,
    PoissonTruncation.prefixHit, PoissonTruncation.tailBound, PoissonTruncation.weight,
    scanHitCoefficient, Rat.cast_sum] using h

set_option maxRecDepth 10000 in
theorem scanProbabilityRationalBounds_two_cells :
    scanProbabilityRationalBounds 1 2 1 2 5 = (2556 / 11743, 2563 / 11743) := by
  decide +kernel

/-- With horizon two, window one, rate one half, and target count two, the
continuous scan probability is enclosed by these explicit rational numbers. -/
theorem scan_probability_two_cell_example :
    let P := scanMeasure (1 / 2 : ℝ≥0) 2 (scanEvent 2 1 2)
    ENNReal.ofReal (2556 / 11743) ≤ P ∧ P ≤ ENNReal.ofReal (2563 / 11743) := by
  simpa [scanProbabilityRationalBounds_two_cells] using
    scan_probability_rational_enclosure (1 / 2 : ℝ≥0) 2 1 2 (by decide) (by decide)
      1 (by norm_num) 1 (by norm_num) 5 (by norm_num)

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.scan_probability_rational_enclosure
#print axioms OMA.S_mo_360554.scan_probability_two_cell_example

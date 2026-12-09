import WidthContinuity
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

namespace OMA.S_mo_360554

private noncomputable def realPoissonMass (r : ℝ≥0) (T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(r : ℝ) * T) * ((r : ℝ) * T) ^ k / (k.factorial : ℝ)

private theorem realPoissonMass_summable (r : ℝ≥0) (T : ℝ) :
    Summable (realPoissonMass r T) := by
  change Summable (fun k : ℕ => Real.exp (-(r : ℝ) * T) *
    ((r : ℝ) * T) ^ k / (k.factorial : ℝ))
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial ((r : ℝ) * T)).mul_left (Real.exp (-(r : ℝ) * T))

private theorem realPoissonMass_nonneg (r : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    0 ≤ realPoissonMass r T k := by
  unfold realPoissonMass
  positivity

private theorem toReal_le_one {p : ℝ≥0∞} (hp : p ≤ 1) : p.toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp

private theorem poisson_mixture_eq_ofReal (r : ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    (p : ℕ → ℝ≥0∞) (hp : ∀ k, p k ≤ 1) :
    (∑' k : ℕ, weight r T k * p k) =
      ENNReal.ofReal (∑' k : ℕ, realPoissonMass r T k * (p k).toReal) := by
  have hnonneg (k : ℕ) : 0 ≤ realPoissonMass r T k * (p k).toReal :=
    mul_nonneg (realPoissonMass_nonneg r hT k) ENNReal.toReal_nonneg
  have hsum := (realPoissonMass_summable r T).of_nonneg_of_le hnonneg
    (fun k => mul_le_of_le_one_right (realPoissonMass_nonneg r hT k) (toReal_le_one (hp k)))
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (realPoissonMass_nonneg r hT k),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp k))]
  rfl

private theorem poisson_mixture_tendsto (r : ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    {a : ℕ → ℕ → ℝ≥0∞} {p : ℕ → ℝ≥0∞} (ha : ∀ m k, a m k ≤ 1)
    (hlim : ∀ k, Tendsto (fun m => a m k) atTop (𝓝 (p k))) :
    Tendsto (fun m => ∑' k : ℕ, weight r T k * a m k) atTop
      (𝓝 (∑' k : ℕ, weight r T k * p k)) := by
  have hp (k : ℕ) : p k ≤ 1 := le_of_tendsto' (hlim k) (fun m => ha m k)
  have term (k : ℕ) : Tendsto (fun m => realPoissonMass r T k * (a m k).toReal) atTop
      (𝓝 (realPoissonMass r T k * (p k).toReal)) :=
    ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp k))).comp
      (hlim k)).const_mul _
  have dom : ∀ᶠ m in (atTop : Filter ℕ), ∀ k,
      ‖realPoissonMass r T k * (a m k).toReal‖ ≤ realPoissonMass r T k := by
    exact Eventually.of_forall fun m k => by
      have hmass := realPoissonMass_nonneg r hT k
      rw [Real.norm_of_nonneg (mul_nonneg hmass ENNReal.toReal_nonneg)]
      exact mul_le_of_le_one_right hmass (toReal_le_one (ha m k))
  have hsum := tendsto_tsum_of_dominated_convergence (realPoissonMass_summable r T) term dom
  rw [poisson_mixture_eq_ofReal r hT p hp]
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum).congr
  intro m
  exact (poisson_mixture_eq_ofReal r hT (a m) (ha m)).symm

/-- Conditional fraction of successful cell words on the `(m+1)`-cell grid,
with its requested width rounded down to a whole number of cells. -/
noncomputable def gridHitCoefficient (T w : ℝ) (n m k : ℕ) : ℝ≥0∞ :=
  (IntegerScan.good (m + 1) ⌊(w / T) * (m + 1 : ℕ)⌋₊ n k : ℝ≥0∞) /
    ((m + 1 : ℕ) : ℝ≥0∞) ^ k

private theorem gridHitCoefficient_le_one (T w : ℝ) (n m k : ℕ) :
    gridHitCoefficient T w n m k ≤ 1 := by
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact_mod_cast IntegerScan.good_le (m + 1) ⌊(w / T) * (m + 1 : ℕ)⌋₊ n k

/-- A single sequence of unconditional Poisson grid probabilities converges to
the original scan measure at every real interior window width. -/
theorem scan_probability_grid_limit (r : ℝ≥0) (T w : ℝ) (hw : 0 < w) (hwT : w < T) (n : ℕ) :
    Tendsto (fun m : ℕ => ∑' k : ℕ, weight r T k * gridHitCoefficient T w n m k)
      atTop (𝓝 (scanMeasure r T (scanEvent T w n))) := by
  have hT := hw.trans hwT
  rw [main r T w n hT hw]
  exact poisson_mixture_tendsto r hT.le (gridHitCoefficient_le_one T w n)
    (conditional_scan_limit T w hw hwT n)

/-- The grid refinement and arrival truncation can advance together. Each term
of this single approximating sequence needs only finitely many cell-word counts. -/
theorem scan_probability_finite_grid_limit (r : ℝ≥0) (T w : ℝ)
    (hw : 0 < w) (hwT : w < T) (n : ℕ) :
    Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 1), weight r T k * gridHitCoefficient T w n m k)
      atTop (𝓝 (scanMeasure r T (scanEvent T w n))) := by
  have hT := hw.trans hwT
  let a (m k : ℕ) := if k < m + 1 then gridHitCoefficient T w n m k else 0
  have ha (m k : ℕ) : a m k ≤ 1 := by
    dsimp [a]
    split
    · exact gridHitCoefficient_le_one T w n m k
    · exact zero_le_one
  have hlim (k : ℕ) : Tendsto (fun m => a m k) atTop
      (𝓝 (sampleLaw T k {x | window T w n k x})) := by
    apply (conditional_scan_limit T w hw hwT n k).congr'
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (if_pos (Nat.lt_succ_of_le hm)).symm
  rw [main r T w n hT hw]
  apply (poisson_mixture_tendsto r hT.le ha hlim).congr
  intro m
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    change weight r T k * (if k < m + 1 then gridHitCoefficient T w n m k else 0) = _
    rw [if_pos (Finset.mem_range.mp hk)]
  · intro k hk
    simp only [Finset.mem_range] at hk
    change weight r T k * (if k < m + 1 then gridHitCoefficient T w n m k else 0) = 0
    rw [if_neg hk, mul_zero]

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.scan_probability_grid_limit
#print axioms OMA.S_mo_360554.scan_probability_finite_grid_limit

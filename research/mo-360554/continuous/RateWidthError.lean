import WidthError
import ScaleProbability
import PoissonTruncation

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_360554

private theorem factorial_weight_succ (μ : ℝ) (k : ℕ) :
    PoissonTruncation.weight μ (k + 1) * ((k : ℝ) + 1) =
      μ * PoissonTruncation.weight μ k := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [PoissonTruncation.weight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private theorem first_factorial_moment (μ : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) * PoissonTruncation.weight μ k) ∧
      (∑' k : ℕ, (k : ℝ) * PoissonTruncation.weight μ k) = μ * Real.exp μ := by
  let f (k : ℕ) := (k : ℝ) * PoissonTruncation.weight μ k
  have hstep (k : ℕ) : f (k + 1) = μ * PoissonTruncation.weight μ k := by
    simpa only [f, Nat.cast_succ, mul_comm ((k : ℝ) + 1)] using factorial_weight_succ μ k
  have hf : Summable f := (summable_nat_add_iff 1).1 (by
    simp_rw [hstep]
    exact (PoissonTruncation.summable_weight μ).mul_left μ)
  refine ⟨hf, ?_⟩
  change (∑' k, f k) = _
  rw [hf.tsum_eq_zero_add]
  simp only [hstep, tsum_mul_left, PoissonTruncation.tsum_weight, f, Nat.cast_zero, zero_mul, zero_add]

private theorem second_factorial_moment (μ : ℝ) :
    Summable (fun k : ℕ => ((k * (k - 1) : ℕ) : ℝ) * PoissonTruncation.weight μ k) ∧
      (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ) * PoissonTruncation.weight μ k) = μ ^ 2 * Real.exp μ := by
  let g (k : ℕ) := ((k * (k - 1) : ℕ) : ℝ) * PoissonTruncation.weight μ k
  have hstep (k : ℕ) : g (k + 1) = μ * ((k : ℝ) * PoissonTruncation.weight μ k) := by
    simp only [g, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_succ]
    calc
      _ = (PoissonTruncation.weight μ (k + 1) * ((k : ℝ) + 1)) * (k : ℝ) := by ring
      _ = _ := by rw [factorial_weight_succ]; ring
  obtain ⟨hf, hfm⟩ := first_factorial_moment μ
  have hg : Summable g := (summable_nat_add_iff 1).1 (by
    simp_rw [hstep]
    exact hf.mul_left μ)
  refine ⟨hg, ?_⟩
  change (∑' k, g k) = _
  rw [hg.tsum_eq_zero_add]
  simp only [hstep, tsum_mul_left, hfm, g, Nat.cast_zero, zero_mul, zero_add]
  ring

private theorem width_coefficient_moment (μ : ℝ) :
    Summable (fun k : ℕ => ((2*k + k*(k-1) : ℕ) : ℝ) * PoissonTruncation.weight μ k) ∧
      (∑' k : ℕ, ((2*k + k*(k-1) : ℕ) : ℝ) * PoissonTruncation.weight μ k) =
        (2*μ + μ^2) * Real.exp μ := by
  have hsplit (k : ℕ) : ((2*k + k*(k-1) : ℕ) : ℝ) * PoissonTruncation.weight μ k =
      2 * ((k : ℝ) * PoissonTruncation.weight μ k) +
        ((k*(k-1) : ℕ) : ℝ) * PoissonTruncation.weight μ k := by
    push_cast
    ring
  obtain ⟨h₁, hs₁⟩ := first_factorial_moment μ
  obtain ⟨h₂, hs₂⟩ := second_factorial_moment μ
  simp_rw [hsplit]
  refine ⟨(h₁.mul_left 2).add h₂, ?_⟩
  rw [(h₁.mul_left 2).tsum_add h₂, tsum_mul_left, hs₁, hs₂]
  ring

private theorem poisson_width_error_sum (r : ℝ≥0) {T δ : ℝ} (hT : 0 ≤ T) :
    (∑' k : ℕ, weight r T k * (((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ)) =
      ENNReal.ofReal ((2 * ((r : ℝ) * T) + ((r : ℝ) * T)^2) * δ) := by
  by_cases hδ : 0 ≤ δ
  · let μ := (r : ℝ) * T
    let C (k : ℕ) : ℝ := (2*k + k*(k-1) : ℕ)
    let W (k : ℕ) := PoissonTruncation.weight μ k
    let f (k : ℕ) := Real.exp (-μ) * (C k * W k) * δ
    have hμ : 0 ≤ μ := by dsimp [μ]; positivity
    have hW (k : ℕ) : 0 ≤ W k := by dsimp [W, PoissonTruncation.weight]; positivity
    have hC (k : ℕ) : 0 ≤ C k := Nat.cast_nonneg _
    have hf (k : ℕ) : 0 ≤ f k :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hC k) (hW k))) hδ
    obtain ⟨hS, hM⟩ := width_coefficient_moment μ
    have hsum : Summable f := (hS.mul_left (Real.exp (-μ))).mul_right δ
    calc
      _ = ENNReal.ofReal (∑' k, f k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hf hsum]
        apply tsum_congr
        intro k
        have he : weight r T k = ENNReal.ofReal (Real.exp (-μ) * W k) := by
          simp only [weight, W, μ, PoissonTruncation.weight, neg_mul, mul_div_assoc]
        rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hC k),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (hW k))]
        congr 1
        dsimp [f]
        ring
      _ = _ := by
        simp only [f, tsum_mul_right, tsum_mul_left]
        change ENNReal.ofReal (Real.exp (-μ) * (∑' k, C k * W k) * δ) = _
        rw [show (∑' k, C k * W k) = _ from hM]
        congr 1
        calc
          _ = (Real.exp (-μ) * Real.exp μ) * (2*μ + μ^2) * δ := by ring
          _ = _ := by rw [← Real.exp_add]; simp [μ]
  · have hδ' : δ ≤ 0 := le_of_not_ge hδ
    rw [ENNReal.ofReal_eq_zero.mpr hδ']
    simp only [mul_zero, tsum_zero]
    symm
    exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ')

/-- For any fixed positive horizon, changing between two interior window widths
changes the unconditional scan probability by at most the stated Poisson moment bound. -/
theorem poisson_scan_width_error (r : ℝ≥0) (T a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < T) (n : ℕ) :
    let pa := scanMeasure r T (scanEvent T a n)
    let pb := scanMeasure r T (scanEvent T b n)
    let μ := (r : ℝ) * T
    let err := ENNReal.ofReal ((2*μ + μ^2) * ((b-a)/T))
    pa ≤ pb + err ∧ pb ≤ pa + err := by
  have hT : 0 < T := (ha.trans_le hab).trans hb
  let p (v : ℝ) (k : ℕ) := sampleLaw T k {x | window T v n k x}
  let e (k : ℕ) := ((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((b-a)/T)
  have hc (k : ℕ) : p a k ≤ p b k + e k ∧ p b k ≤ p a k + e k := by
    have scale (v : ℝ) := conditional_scan_scale 1 (v/T) T zero_le_one hT n k
    simp only [one_mul, div_mul_cancel₀ _ hT.ne'] at scale
    dsimp only [p, e]
    rw [scale a, scale b, sub_div]
    exact conditional_width_error (a/T) (b/T) (div_pos ha hT)
      (div_le_div_of_nonneg_right hab hT.le) ((div_lt_one hT).2 hb) n k
  have herr := poisson_width_error_sum r (δ := (b-a)/T) hT.le
  have transfer {u v : ℝ} (h : ∀ k, p u k ≤ p v k + e k) :
      (∑' k, weight r T k * p u k) ≤ (∑' k, weight r T k * p v k) +
        ENNReal.ofReal ((2 * ((r : ℝ) * T) + ((r : ℝ) * T)^2) * ((b-a)/T)) := by
    rw [← herr, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro k
    change weight r T k * p u k ≤ weight r T k * p v k + weight r T k * e k
    rw [← mul_add]
    exact mul_le_mul_right (h k) _
  dsimp only
  rw [main r T a n hT ha, main r T b n hT (ha.trans_le hab)]
  exact ⟨transfer (fun k => (hc k).1), transfer (fun k => (hc k).2)⟩

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.poisson_scan_width_error

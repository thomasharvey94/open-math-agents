import Mathlib

/-! Algebraic implications used in the proof of the Pearson matrix bounds. -/

namespace PearsonBounds

private theorem normalized_mono_nonneg {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hk : 0 < k) :
    a / Real.sqrt (a^2+k) ≤ b / Real.sqrt (b^2+k) := by
  have hb : 0 ≤ b := ha.trans hab
  have ha' : 0 < a^2+k := by positivity
  have hb' : 0 < b^2+k := by positivity
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr ha') (Real.sqrt_pos.mpr hb')).mpr
  have he : (a * Real.sqrt (b^2+k))^2 ≤ (b * Real.sqrt (a^2+k))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]
    nlinarith [mul_nonneg hk.le (show 0 ≤ b^2-a^2 by nlinarith [sq_le_sq' (by linarith) hab])]
  exact le_of_sq_le_sq he (by positivity)

private theorem normalized_mono {k : ℝ} (hk : 0 < k) :
    Monotone (fun z : ℝ => z / Real.sqrt (z^2+k)) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact normalized_mono_nonneg ha hab hk
  by_cases hb : 0 ≤ b
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (Real.sqrt_nonneg _)).trans
      (div_nonneg hb (Real.sqrt_nonneg _))
  have h := normalized_mono_nonneg (neg_nonneg.mpr (le_of_not_ge hb)) (neg_le_neg hab) hk
  simpa only [neg_sq, neg_div, neg_le_neg_iff] using h

/-- The cosine of the transformed angle, written using its signed dot product
and its positive area, lies between its two principal-axis extremizers. -/
theorem gram_angle_interval {ρ e c : ℝ} (hρ : |ρ| < 1) (he : 0 ≤ e) (he1 : e < 1)
    (hc : |c| ≤ 1) :
    let k := (1-e^2)*(1-ρ^2)
    let r := (ρ+e*c)/Real.sqrt ((ρ+e*c)^2+k)
    (ρ-e)/(1-e*ρ) ≤ r ∧ r ≤ (ρ+e)/(1+e*ρ) := by
  dsimp only
  have hρ' := abs_lt.mp hρ
  have hk : 0 < (1-e^2)*(1-ρ^2) := by
    apply mul_pos <;> nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith),
      mul_pos (sub_pos.mpr hρ'.2) (show 0 < 1+ρ by linarith [hρ'.1])]
  have hprod : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ.le).trans_lt he1
  have hlo : 0 ≤ 1-e*ρ := by linarith [(abs_lt.mp hprod).2]
  have hhi : 0 ≤ 1+e*ρ := by linarith [(abs_lt.mp hprod).1]
  have hmin := normalized_mono hk (show ρ-e ≤ ρ+e*c by
    nlinarith [mul_nonneg he (show 0 ≤ 1+c by linarith [(abs_le.mp hc).1])])
  have hmax := normalized_mono hk (show ρ+e*c ≤ ρ+e by
    nlinarith [mul_nonneg he (sub_nonneg.mpr (abs_le.mp hc).2)])
  dsimp only at hmin hmax
  rw [show (ρ-e)^2 + (1-e^2)*(1-ρ^2) = (1-e*ρ)^2 by ring, Real.sqrt_sq hlo] at hmin
  rw [show (ρ+e)^2 + (1-e^2)*(1-ρ^2) = (1+e*ρ)^2 by ring, Real.sqrt_sq hhi] at hmax
  exact ⟨hmin, hmax⟩

/-- An angle-distortion interval turns into an additive correlation bound. -/
theorem distortion {r ρ e : ℝ} (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    |r-ρ| * (1-e*|ρ|) ≤ e*(1-ρ^2) := by
  have hp : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ).trans_lt he1
  have hleft : 0 < 1-e*ρ := by linarith [(abs_lt.mp hp).2]
  have hright : 0 < 1+e*ρ := by linarith [(abs_lt.mp hp).1]
  have hl := (div_le_iff₀ hleft).mp lower
  have hu := (le_div_iff₀ hright).mp upper
  by_cases hs : ρ ≤ r
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have horder : 1-e*|ρ| ≤ 1+e*ρ := by
      nlinarith [mul_nonneg he (show 0 ≤ |ρ| + ρ by linarith [neg_le_abs ρ])]
    calc
      _ ≤ (r-ρ)*(1+e*ρ) := mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr hs)
      _ ≤ _ := by nlinarith
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
    have horder : 1-e*|ρ| ≤ 1-e*ρ := by
      nlinarith [mul_nonneg he (sub_nonneg.mpr (le_abs_self ρ))]
    calc
      _ ≤ (ρ-r)*(1-e*ρ) := by
        rw [neg_sub]
        exact mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr (le_of_not_ge hs))
      _ ≤ _ := by nlinarith

/-- The uniform threshold is obtained by completing a square in |ρ|. -/
theorem necessary_eccentricity {r ρ e t : ℝ} (ht1 : t ≤ |r-ρ|)
    (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    t / (1 + t^2/4) ≤ e := by
  have hd := distortion hρ he he1 lower upper
  have hpos : 0 ≤ 1-e*|ρ| :=
    sub_nonneg.mpr ((mul_le_of_le_one_right he hρ).trans he1.le)
  have hh := (mul_le_mul_of_nonneg_right ht1 hpos).trans hd
  have hsq := sq_nonneg (|ρ| - t/2)
  rw [sub_sq, sq_abs] at hsq
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg he hsq]

/-- Pair events may be assigned to a common latent plane. Only the number of
distinct planes enters the union bound, regardless of dependence. -/
theorem simultaneous_from_planes {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (assign : ι → κ) (r : ι → Ω → ℝ) (ρ : ι → ℝ) (e : κ → Ω → ℝ)
    (t : ℝ) (B : ℝ) (hρ : ∀ i, |ρ i| ≤ 1)
    (he : ∀ k ω, 0 ≤ e k ω ∧ e k ω < 1)
    (interval : ∀ i ω, let η := e (assign i) ω
      (ρ i-η)/(1-η*ρ i) ≤ r i ω ∧ r i ω ≤ (ρ i+η)/(1+η*ρ i))
    (tail : ∀ k, μ.real {ω | t/(1+t^2/4) ≤ e k ω} ≤ B) :
    μ.real {ω | ∃ i, t ≤ |r i ω - ρ i|} ≤ Fintype.card κ * B := by
  classical
  let E : κ → Set Ω := fun k => {ω | t/(1+t^2/4) ≤ e k ω}
  have incl : {ω | ∃ i, t ≤ |r i ω - ρ i|} ⊆ ⋃ k, E k := by
    rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨assign i, necessary_eccentricity hi (hρ i)
      (he _ _).1 (he _ _).2 (interval i ω).1 (interval i ω).2⟩
  calc
    _ ≤ μ.real (⋃ k, E k) := MeasureTheory.measureReal_mono incl
    _ ≤ ∑ k, μ.real (E k) := MeasureTheory.measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : κ, B := Finset.sum_le_sum fun k _ => tail k
    _ = _ := by simp

end PearsonBounds

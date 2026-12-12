import EfficiencyBound

/-! Aggregating time can only make a known-load peak look more attainable.
The command in the coarse interval preserves the total storage change. -/
namespace Storage.Efficient
open Finset
noncomputable section

/-- H is the duration in hours of the whole block. Each nonnegative weight
is a fraction of that duration. -/
theorem aggregate {ι : Type} (e : Efficiency) (s : Period)
    (T : Finset ι) (w d p : ι → ℝ) {C D P : ℝ}
    (pos : ∀ i ∈ T, 0 ≤ w i) (total : ∑ i ∈ T, w i = 1)
    (loads : ∀ i ∈ T, 0 ≤ d i)
    (ok : ∀ i ∈ T, -C ≤ p i ∧ p i ≤ D ∧ 0 ≤ d i - p i ∧ d i - p i ≤ P) :
    let demand := ∑ i ∈ T, w i * d i
    let energy := ∑ i ∈ T, w i * draw e s (p i)
    ∃ command : ℝ, -C ≤ command ∧ command ≤ D ∧
      0 ≤ demand - command ∧ demand - command ≤ P ∧
      draw e s command = energy ∧ (∑ i ∈ T, w i * p i) ≤ command := by
  let demand := ∑ i ∈ T, w i * d i
  let energy := ∑ i ∈ T, w i * draw e s (p i)
  let average := ∑ i ∈ T, w i * p i
  let cmd := power e s energy
  have exactDraw : draw e s cmd = energy := draw_power e s energy
  have mono := (draw_strict e s).monotone
  have avgLow : -C ≤ average := by
    calc
      -C = ∑ i ∈ T, w i * (-C) := by rw [← sum_mul,total,one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ok i hi).1 (pos i hi)
  have low : average ≤ cmd := by
    apply (draw_strict e s).le_iff_le.mp
    rw [exactDraw,draw]
    unfold average
    split
    · rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (draw_supports e s (p i)).1 (pos i hi)
    · rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (draw_supports e s (p i)).2 (pos i hi)
  have high : cmd ≤ D := by
    apply (draw_strict e s).le_iff_le.mp
    rw [exactDraw]
    calc
      energy ≤ ∑ i ∈ T, w i * draw e s D := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (mono (ok i hi).2.1) (pos i hi)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have cap : demand - average ≤ P := by
    unfold demand average
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ T, w i * P := by
        apply sum_le_sum
        intro i hi
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (ok i hi).2.2.2 (pos i hi)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have floor : cmd ≤ demand := by
    apply (draw_strict e s).le_iff_le.mp
    rw [exactDraw]
    apply le_trans _ (draw_supports e s demand).2
    unfold demand
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pos i hi)
    apply le_trans (mono (show p i ≤ d i by linarith [(ok i hi).2.2.1]))
    rw [draw]
    split
    next h => rw [show d i = 0 from le_antisymm h (loads i hi)]; simp
    next => exact le_rfl
  exact ⟨cmd,avgLow.trans low,high,sub_nonneg.mpr floor,
    (sub_le_sub_left low demand).trans cap,exactDraw,low⟩

end
end Storage.Efficient
#print axioms Storage.Efficient.aggregate

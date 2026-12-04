import Mathlib

/-! Shared forecast shocks act on a whole group at once.  The relevant
coefficient of a group is its net signed sensitivity, so sensitivities can
cancel inside a group before absolute values are taken. -/
namespace GroupedForecasts
open Finset

variable {G : Type*} [Fintype G]

/-- Net signed sensitivity of a forecast group, aggregated over its members. -/
def groupSensitivity {I : Type*} (members : G → Finset I)
    (slotSign sensitivity : I → ℝ) (g : G) : ℝ :=
  ∑ i ∈ members g, slotSign i * sensitivity i

def shockError (nominal : ℝ) (netSensitivity shock : G → ℝ) : ℝ :=
  nominal + ∑ g, netSensitivity g * shock g

/-- Summing each group's member effects is the same as multiplying that
group's net signed sensitivity by its shared bias. -/
theorem aggregateByGroup {I : Type*} (members : G → Finset I)
    (slotSign sensitivity : I → ℝ) (shock : G → ℝ) :
    (∑ g, ∑ i ∈ members g, slotSign i * sensitivity i * shock g) =
      ∑ g, groupSensitivity members slotSign sensitivity g * shock g := by
  simp [groupSensitivity, Finset.sum_mul, mul_assoc]

/-- Every admissible choice of independent shared group biases obeys this
worst-error upper bound. -/
theorem shockError_upper (nominal : ℝ) (netSensitivity shock : G → ℝ)
    (hshock : ∀ g, |shock g| ≤ 1) :
    |shockError nominal netSensitivity shock| ≤
      |nominal| + ∑ g, |netSensitivity g| := by
  have hpert : |∑ g, netSensitivity g * shock g| ≤ ∑ g, |netSensitivity g| := by
    calc
      _ ≤ ∑ g, |netSensitivity g * shock g| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ g, |netSensitivity g| := by
        apply Finset.sum_le_sum
        intro g hg
        rw [abs_mul]
        nlinarith [abs_nonneg (netSensitivity g), hshock g]
  have htri := abs_sub_le (nominal + ∑ g, netSensitivity g * shock g)
    (∑ g, netSensitivity g * shock g) 0
  have htri' : |nominal + ∑ g, netSensitivity g * shock g| ≤
      |nominal| + |∑ g, netSensitivity g * shock g| := by
    simpa using htri
  simpa [shockError, add_comm, add_left_comm, add_assoc] using
    htri'.trans (add_le_add_right hpert |nominal|)

/-- For independent group biases in [-1,1], the worst absolute error is the
nominal absolute error plus the sum of absolute net group sensitivities. -/
theorem exactWorst (nominal : ℝ) (netSensitivity : G → ℝ) :
    ∃ shock : G → ℝ, (∀ g, |shock g| ≤ 1) ∧
      |shockError nominal netSensitivity shock| =
        |nominal| + ∑ g, |netSensitivity g| := by
  let direction : ℝ := if 0 ≤ nominal then 1 else -1
  let shock : G → ℝ := fun g =>
    direction * (if 0 ≤ netSensitivity g then 1 else -1)
  refine ⟨shock, ?_, ?_⟩
  · intro g
    dsimp [shock]
    have hd : |direction| = 1 := by
      dsimp [direction]
      split_ifs <;> norm_num
    have hc : |if 0 ≤ netSensitivity g then (1:ℝ) else -1| = 1 := by
      split_ifs <;> norm_num
    rw [abs_mul, hd, hc]
    norm_num
  · have hprod (g : G) : netSensitivity g * shock g =
        direction * |netSensitivity g| := by
      dsimp [shock]
      split_ifs with hg
      · rw [abs_of_nonneg hg]
        ring
      · have hneg : netSensitivity g < 0 := lt_of_not_ge hg
        rw [abs_of_neg hneg]
        ring
    have hsum : shockError nominal netSensitivity shock =
        nominal + direction * (∑ g, |netSensitivity g|) := by
      simp only [shockError]
      rw [Finset.sum_congr rfl (fun g _ => hprod g), ← Finset.mul_sum]
    rw [hsum]
    dsimp [direction]
    split_ifs with hn
    · have hr : 0 ≤ ∑ g, |netSensitivity g| := Finset.sum_nonneg fun g _ => abs_nonneg _
      rw [one_mul, abs_of_nonneg (add_nonneg hn hr), abs_of_nonneg hn]
    · have hn' : nominal < 0 := lt_of_not_ge hn
      have hr : 0 ≤ ∑ g, |netSensitivity g| := Finset.sum_nonneg fun g _ => abs_nonneg _
      rw [show nominal + -1 * (∑ g, |netSensitivity g|) =
        nominal - (∑ g, |netSensitivity g|) by ring,
        abs_of_nonpos (by linarith), abs_of_neg hn']
      ring

/-- Two opposite slot signs cancel exactly when both forecast errors share a
single group bias; independent per-load errors would not cancel. -/
example :
    (∑ g : Fin 1, |(if g = 0 then (1:ℝ) else 0) +
      (if g = 0 then -1 else 0)|) = 0 := by
  norm_num

/-- With separate groups, the same two loads have total absolute group
sensitivity 2. Thus equal nominal schedules can have different robust scores. -/
example :
    (∑ g : Fin 2, |if g = 0 then (1:ℝ) else if g = 1 then -1 else 0|) = 2 := by
  norm_num

#print axioms exactWorst
#print axioms aggregateByGroup
#print axioms shockError_upper
end GroupedForecasts

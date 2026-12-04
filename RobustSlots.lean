import Mathlib

/-! Exact worst-case error for a fixed assignment under independent interval
uncertainty.  The slot signs are fixed; each load may vary independently. -/
namespace RobustSlots
open Finset

variable {ι : Type*} [Fintype ι]

def rawError (sign mid : ι → ℝ) (target : ℝ) : ℝ :=
  (∑ i, sign i * mid i) - (Fintype.card ι : ℝ) * target

def radiusTotal (radius : ι → ℝ) : ℝ := ∑ i, radius i

theorem rawError_upper (sign mid radius load : ι → ℝ) (target : ℝ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (_hrad : ∀ i, 0 ≤ radius i)
    (hload : ∀ i, |load i - mid i| ≤ radius i) :
    |(∑ i, sign i * load i) - (Fintype.card ι : ℝ) * target| ≤
      |rawError sign mid target| + radiusTotal radius := by
  have hpert : |∑ i, sign i * load i - ∑ i, sign i * mid i| ≤ radiusTotal radius := by
    calc
      _ = |∑ i, (sign i * load i - sign i * mid i)| := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i, |sign i * load i - sign i * mid i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, radius i := by
        apply Finset.sum_le_sum
        intro i hi
        have hs : |sign i| = 1 := by
          rcases hsign i with h | h <;> simp [h]
        calc
          |sign i * load i - sign i * mid i| = |sign i| * |load i - mid i| := by
            rw [← mul_sub, abs_mul]
          _ ≤ radius i := by rw [hs, one_mul]; exact hload i
      _ = radiusTotal radius := rfl
  have heq : (∑ i, sign i * load i) - (Fintype.card ι : ℝ) * target =
      rawError sign mid target + (∑ i, sign i * load i - ∑ i, sign i * mid i) := by
    simp [rawError]
  rw [heq]
  let e := ∑ i, sign i * load i - ∑ i, sign i * mid i
  have htri := abs_sub_le (rawError sign mid target + e) e 0
  have htri' : |rawError sign mid target + e| ≤
      |rawError sign mid target| +
        |e| := by
    simpa using htri
  exact htri'.trans (by
    simpa [e, add_comm, add_left_comm, add_assoc] using
      add_le_add_right hpert |rawError sign mid target|)

theorem rawError_attained (sign mid radius : ι → ℝ) (target : ℝ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hrad : ∀ i, 0 ≤ radius i) :
    ∃ load : ι → ℝ, (∀ i, |load i - mid i| ≤ radius i) ∧
      |(∑ i, sign i * load i) - (Fintype.card ι : ℝ) * target| =
        |rawError sign mid target| + radiusTotal radius := by
  let b := rawError sign mid target
  let direction : ℝ := if 0 ≤ b then 1 else -1
  let load : ι → ℝ := fun i => mid i + direction * sign i * radius i
  refine ⟨load, ?_, ?_⟩
  · intro i
    simp only [load]
    rw [show load i - mid i = direction * sign i * radius i by dsimp [load]; ring,
      abs_mul, abs_mul]
    have hs : |sign i| = 1 := by
      rcases hsign i with h | h <;> simp [h]
    have hd : |direction| = 1 := by dsimp [direction]; split_ifs <;> norm_num
    rw [hd, hs, one_mul, one_mul, abs_of_nonneg (hrad i)]
  · have hsum : (∑ i, sign i * load i) - (Fintype.card ι : ℝ) * target =
        b + direction * radiusTotal radius := by
      simp only [load]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have hsquare (i : ι) : sign i * (direction * sign i * radius i) = direction * radius i := by
        rcases hsign i with h | h <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ => hsquare i)]
      simp [b, rawError, radiusTotal]
      rw [← Finset.mul_sum]
      ring
    rw [hsum]
    have hr : 0 ≤ radiusTotal radius := Finset.sum_nonneg fun i _ => hrad i
    change |b + (if 0 ≤ b then 1 else -1) * radiusTotal radius| = |b| + radiusTotal radius
    split_ifs with hb
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg hb]
      ring
    · have hb' : b < 0 := lt_of_not_ge hb
      rw [abs_of_nonpos (by nlinarith), abs_of_neg hb']
      ring

/-- Dividing by a positive population size gives the normalized exact error. -/
theorem normalized_exact (sign mid radius : ι → ℝ) (target n : ℝ)
    (hn : (Fintype.card ι : ℝ) = n) (hnpos : 0 < n)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hrad : ∀ i, 0 ≤ radius i) :
    ∃ load : ι → ℝ, (∀ i, |load i - mid i| ≤ radius i) ∧
      |(∑ i, sign i * load i) / n - target| =
        |(∑ i, sign i * mid i) / n - target| + radiusTotal radius / n := by
  obtain ⟨load, hload, heq⟩ := rawError_attained sign mid radius target hsign hrad
  refine ⟨load, hload, ?_⟩
  have hraw : |(∑ i, sign i * load i) - n * target| =
      |(∑ i, sign i * mid i) - n * target| + radiusTotal radius := by
    simpa [rawError, hn, radiusTotal] using heq
  have hloadForm : (∑ i, sign i * load i) / n - target =
      ((∑ i, sign i * load i) - n * target) / n := by field_simp
  have hmidForm : (∑ i, sign i * mid i) / n - target =
      ((∑ i, sign i * mid i) - n * target) / n := by field_simp
  rw [hloadForm, hmidForm, abs_div, abs_div, abs_of_pos hnpos, hraw]
  have hnne : n ≠ 0 := ne_of_gt hnpos
  field_simp

#print axioms rawError_upper
#print axioms rawError_attained
#print axioms normalized_exact
end RobustSlots

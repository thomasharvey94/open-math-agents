import Mathlib

open Matrix
open scoped BigOperators Matrix

namespace Calibration.FlatCriterion

/-- On the integer sphere of radius `s * sqrt(card ι)`, an odd multiple of
`s` in every coordinate forces every absolute value to be exactly `s`. -/
theorem flat_iff_odd_multiple {ι : Type*} [Fintype ι]
    (y : ι → ℤ) (s : ℤ) (hs : 0 < s)
    (energy : ∑ i, (y i)^2 = (Fintype.card ι : ℤ) * s^2) :
    (∀ i, y i = s ∨ y i = -s) ↔ (∀ i, ∃ k : ℤ, y i = s * (2*k+1)) := by
  constructor
  · intro h i
    rcases h i with hi | hi
    · exact ⟨0, by simp [hi]⟩
    · exact ⟨-1, by simp [hi]⟩
  · intro h
    have nonneg (i : ι) : 0 ≤ (y i)^2 - s^2 := by
      obtain ⟨k, hk⟩ := h i
      have hsq : 1 ≤ (2*k+1)^2 := by
        by_cases hsign : 0 ≤ k
        · nlinarith [sq_nonneg k]
        · have hk' : k ≤ -1 := by omega
          nlinarith [sq_nonneg (k+1)]
      rw [hk, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsq)]
    have zero : ∑ i, ((y i)^2 - s^2) = 0 := by
      simp [Finset.sum_sub_distrib, energy]
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp zero i (Finset.mem_univ i)
    have hp : (y i - s) * (y i + s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with he | he <;> omega

/-- Integer Parseval equality for a sign input to a scaled orthogonal transform. -/
theorem sign_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ)
    (x : ι → ℤ) (s : ℤ) (gram : Hᵀ * H = (s^2) • (1 : Matrix ι ι ℤ))
    (signs : ∀ i, x i = 1 ∨ x i = -1) :
    ∑ i, ((H *ᵥ x) i)^2 = (Fintype.card ι : ℤ) * s^2 := by
  have xx (i : ι) : x i * (s ^ 2 * x i) = s ^ 2 := by
    rcases signs i with h | h <;> simp [h]
  calc
    ∑ i, ((H *ᵥ x) i)^2 = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by simp [dotProduct, pow_two]
    _ = x ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ x)) := (Matrix.dotProduct_transpose_mulVec H x (H *ᵥ x)).symm
    _ = ∑ i, x i * (s^2 * x i) := by
      rw [Matrix.mulVec_mulVec, gram, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    _ = _ := by simp_rw [xx]; simp

theorem hadamard_flat_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ)
    (x : ι → ℤ) (s : ℤ) (hs : 0 < s)
    (gram : Hᵀ * H = (s^2) • (1 : Matrix ι ι ℤ))
    (signs : ∀ i, x i = 1 ∨ x i = -1) :
    (∀ i, (H *ᵥ x) i = s ∨ (H *ᵥ x) i = -s) ↔
      (∀ i, ∃ k : ℤ, (H *ᵥ x) i = s * (2*k+1)) :=
  flat_iff_odd_multiple _ s hs (sign_energy H x s gram signs)

#print axioms hadamard_flat_iff

/-- The order-36 residue tests pick out precisely the odd multiples of six,
including the negative ones. -/
theorem mod_three_four_iff (z : ℤ) :
    3 ∣ z ∧ z % 4 = 2 ↔ ∃ k : ℤ, z = 6 * (2*k+1) := by
  constructor
  · rintro ⟨⟨t, ht⟩, hmod⟩
    exact ⟨z / 12, by omega⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨2*(2*t+1), by ring⟩, by omega⟩

theorem order36_flat_iff (H : Matrix (Fin 36) (Fin 36) ℤ) (x : Fin 36 → ℤ)
    (gram : Hᵀ * H = (36 : ℤ) • 1) (signs : ∀ i, x i = 1 ∨ x i = -1) :
    (∀ i, (H *ᵥ x) i = 6 ∨ (H *ᵥ x) i = -6) ↔
      ∀ i, 3 ∣ (H *ᵥ x) i ∧ (H *ᵥ x) i % 4 = 2 := by
  rw [hadamard_flat_iff H x 6 (by decide) (by simpa using gram) signs]
  exact forall_congr' (fun i => (mod_three_four_iff _).symm)

#print axioms order36_flat_iff
end Calibration.FlatCriterion

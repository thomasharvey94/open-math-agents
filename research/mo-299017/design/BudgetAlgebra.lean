import Mathlib

namespace GaussianReadingBudget

/-- The cubic Laplace-transform lower bound used in the binary-prior argument. -/
noncomputable def lowerCubic (s : ℝ) : ℝ := 1 - s + s^2 - 5*s^3/3

/-- One fewer than two measurements per coordinate fails the stated risk
target in dimensions at least nine, using only the cubic minorant. -/
theorem one_reading_short (n : ℕ) (hn : 9 ≤ n) :
    (n : ℝ)/((n : ℝ)+2) < lowerCubic ((2*(n : ℝ)-1)/(n : ℝ)^2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp : 9 + (k : ℝ) ≠ 0 := by positivity
  have hd : (9 + (k : ℝ)) + 2 ≠ 0 := by positivity
  rw [← sub_pos]
  have ident : lowerCubic ((2*(9+(k:ℝ))-1)/(9+k)^2) - (9+k:ℝ)/(9+k+2)
      = (3*(k:ℝ)^5 + 113*k^4 + 1597*k^3 + 10167*k^2 + 25973*k + 10207) /
        (3*(9+k)^6*(9+k+2)) := by
    unfold lowerCubic
    field_simp
    ring
  rw [ident]
  positivity

/-- Worst-case bias plus total variance of two averaged readings of every
coordinate after applying the scalar shrinkage factor. -/
theorem repeated_coordinate_upper (n : ℝ) (hn : 0 ≤ n) :
    (1-2/(n+2))^2 + n*(2/(n+2))^2/2 = n/(n+2) := by
  have h : n+2 ≠ 0 := by positivity
  field_simp
  ring

#print axioms one_reading_short
#print axioms repeated_coordinate_upper

end GaussianReadingBudget

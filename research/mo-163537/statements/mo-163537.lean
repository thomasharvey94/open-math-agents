import Mathlib

/-!
# Reusing a retained search space after an edit to a symmetric matrix

Source: https://mathoverflow.net/questions/163537
Credit: @thomasharvey94

The stored columns include their full residuals. In a common orthogonal frame, P
projects onto the space complementary to the retained vectors. The stored block
C = A - P A P therefore fixes both the retained and the mixed blocks.
-/

namespace OMA.S_mo_163537

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Op (n : ℕ) := Module.End ℝ (Space n)

def below {n : ℕ} (A B : Op n) : Prop :=
  ∀ x, inner ℝ x (A x) ≤ inner ℝ x (B x)

def admissible {n : ℕ} (P C : Op n) (a b : ℝ) (A : Op n) : Prop :=
  A.IsSymmetric ∧ A - P*A*P = C ∧ below (a • P) (P*A*P) ∧ below (P*A*P) (b • P)

noncomputable def eig {n : ℕ} {A : Op n} (hA : A.IsSymmetric) : Fin n → ℝ :=
  hA.eigenvalues (by simp [Space])

/-- Lower and upper endpoints can each occur for a single completion, simultaneously
for all ordered eigenvalues (the leading two included). An edit may be indefinite. -/
theorem main : ∀ (n : ℕ) (P C D : Op n) (a b : ℝ),
    P.IsSymmetric → P*P=P → C.IsSymmetric → P*C*P=0 →
    D.IsSymmetric → a ≤ b →
    admissible P C a b (C + a • P) ∧ admissible P C a b (C + b • P) ∧
    ∀ (A : Op n) (hA : admissible P C a b A)
      (hL : (C + a • P + D).IsSymmetric) (hU : (C + b • P + D).IsSymmetric)
      (hN : (A+D).IsSymmetric) (j : Fin n),
      eig hL j ≤ eig hN j ∧ eig hN j ≤ eig hU j := by
  sorry

end OMA.S_mo_163537

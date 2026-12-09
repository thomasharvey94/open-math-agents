import HadamardBent

open Matrix
open scoped Kronecker

namespace HadamardBent.OrderTwelve

/-- The order-12 Paley matrix. Its 11×11 core uses the nonzero quadratic
residues modulo 11; the diagonal is negative. -/
def H (i j : Fin 12) : ℤ :=
  if i = 0 ∨ j = 0 then 1
  else if (j.val + 11 - i.val) % 11 ∈ ([1,3,4,5,9] : List ℕ) then 1 else -1

abbrev matrix : Matrix (Fin 12) (Fin 12) ℤ := H

theorem signs : SignMatrix matrix := by
  intro i j
  unfold matrix H
  by_cases h : i = 0 ∨ j = 0
  · rw [if_pos h]
    exact Or.inl rfl
  · rw [if_neg h]
    by_cases q : (j.val + 11 - i.val) % 11 ∈ ([1,3,4,5,9] : List ℕ)
    · rw [if_pos q]
      exact Or.inl rfl
    · rw [if_neg q]
      exact Or.inr rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gram : matrix * matrixᵀ = (12 : ℤ) • 1 := by
  apply Matrix.ext
  decide +kernel

theorem length144_hadamard : SignMatrix (matrix ⊗ₖ matrix) ∧
    (matrix ⊗ₖ matrix) * (matrix ⊗ₖ matrix)ᵀ = (144 : ℤ) • 1 :=
  ⟨tensor_sign matrix signs, tensor_gram matrix 12 gram⟩

theorem eigenvector (i j : Fin 12) :
    ((matrix ⊗ₖ matrix) *ᵥ (fun p : Fin 12 × Fin 12 => matrix p.2 p.1)) (i,j) =
      12 * matrix j i := by
  change ((matrix ⊗ₖ matrix) *ᵥ (fun p : Fin 12 × Fin 12 => matrixᵀ p.1 p.2)) (i,j) = _
  rw [kronecker_action, transpose_eigen matrix 12 gram]
  rfl

theorem family144_flat (a b : Fin 12) : SignMatrix (family matrix a b) ∧
    ∀ i j, transform matrix (family matrix a b) i j = 12 ∨
      transform matrix (family matrix a b) i j = -12 :=
  family_flat matrix 12 gram signs a b

theorem family144_orthogonal (a b c d : Fin 12) :
    inner (family matrix a b) (family matrix c d) = if (a,b) = (c,d) then 144 else 0 :=
  family_orthogonal matrix 12 gram a b c d

end HadamardBent.OrderTwelve

#print axioms HadamardBent.OrderTwelve.gram
#print axioms HadamardBent.OrderTwelve.eigenvector
#print axioms HadamardBent.OrderTwelve.family144_orthogonal

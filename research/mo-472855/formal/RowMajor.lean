import HadamardBent

open Matrix
open scoped Kronecker

namespace HadamardBent.RowMajor

/-- Position j + n*i carries entry (i,j). -/
def flatten {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (t : Fin (n*n)) : ℤ :=
  let ij := finProdFinEquiv.symm t
  X ij.1 ij.2

def square {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n*n)) (Fin (n*n)) ℤ :=
  (H ⊗ₖ H).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem action {n : ℕ} (H X : Matrix (Fin n) (Fin n) ℤ) :
    square H *ᵥ flatten X = flatten (transform H X) := by
  rw [square, Matrix.submatrix_mulVec_equiv]
  have heq : (flatten X ∘ finProdFinEquiv) = fun p : Fin n × Fin n => X p.1 p.2 := by
    funext p
    simp [flatten]
  rw [Equiv.symm_symm, heq]
  funext t
  exact kronecker_action H X _ _

theorem eigenvector {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (h : ℤ) (hg : H*Hᵀ = h • 1) :
    square H *ᵥ flatten Hᵀ = h • flatten Hᵀ := by
  rw [action, transpose_eigen H h hg]
  rfl

end HadamardBent.RowMajor

#print axioms HadamardBent.RowMajor.action
#print axioms HadamardBent.RowMajor.eigenvector

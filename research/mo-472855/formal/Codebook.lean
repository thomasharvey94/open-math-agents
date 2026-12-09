import HadamardBent

open Matrix
open scoped Kronecker

namespace HadamardBent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]

/-- Each row lists a whole codeword in row-major order. -/
def codebook (H : Matrix ι ι ℤ) : Matrix (ι × ι) (ι × ι) ℤ :=
  fun p q => family H p.1 p.2 q.1 q.2

theorem codebook_gram (H : Matrix ι ι ℤ) (h : ℤ) (hg : H*Hᵀ = h • 1) :
    codebook H * (codebook H)ᵀ = (h*h) • 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, codebook]
  rw [Finset.sum_comm]
  change inner (family H a b) (family H c d) = _
  rw [family_orthogonal H h hg]
  simp [Matrix.one_apply, mul_ite]

theorem codebook_flat (H : Matrix ι ι ℤ) (h : ℤ) (hg : H*Hᵀ = h • 1)
    (hh : SignMatrix H) : SignMatrix (codebook H) ∧
    ∀ p q : ι × ι, ((H ⊗ₖ H) *ᵥ codebook H p) q = h ∨ ((H ⊗ₖ H) *ᵥ codebook H p) q = -h := by
  constructor
  · exact fun p q => (family_flat H h hg hh p.1 p.2).1 q.1 q.2
  · rintro ⟨a,b⟩ ⟨i,j⟩
    change ((H ⊗ₖ H) *ᵥ (fun q => family H a b q.1 q.2)) (i,j) = h ∨
      ((H ⊗ₖ H) *ᵥ (fun q => family H a b q.1 q.2)) (i,j) = -h
    rw [kronecker_action]
    exact (family_flat H h hg hh a b).2 i j

theorem family_injective (H : Matrix ι ι ℤ) (h : ℤ) (hh : h ≠ 0) (hg : H*Hᵀ = h • 1) :
    Function.Injective (fun p : ι × ι => family H p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change family H a b = family H c d at he
  by_contra hp
  have hcross := family_orthogonal H h hg a b c d
  have hself := family_orthogonal H h hg c d c d
  rw [if_neg hp, he] at hcross
  rw [if_pos rfl] at hself
  exact (mul_ne_zero hh hh) (hself.symm.trans hcross)

end HadamardBent

#print axioms HadamardBent.codebook_gram
#print axioms HadamardBent.codebook_flat

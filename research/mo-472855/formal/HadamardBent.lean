import Mathlib

open Matrix
open scoped Kronecker

namespace HadamardBent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsSign (z : ℤ) : Prop := z = 1 ∨ z = -1

def SignMatrix (H : Matrix ι ι ℤ) : Prop := ∀ i j, IsSign (H i j)

private theorem sign_mul {x y : ℤ} (hx : IsSign x) (hy : IsSign y) : IsSign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [IsSign]

def transform (H X : Matrix ι ι ℤ) := H * X * Hᵀ

def perm (e : ι ≃ ι) (d : ι → ℤ) : Matrix ι ι ℤ :=
  fun i j => if i = e j then d i else 0

def code (H : Matrix ι ι ℤ) (e : ι ≃ ι) (d : ι → ℤ) := Hᵀ * perm e d

theorem code_apply (H : Matrix ι ι ℤ) (e : ι ≃ ι) (d : ι → ℤ) (i j : ι) :
    code H e d i j = H (e j) i * d (e j) := by
  simp [code, perm, Matrix.mul_apply, mul_ite]

theorem perm_mul_transpose (H : Matrix ι ι ℤ) (e : ι ≃ ι) (d : ι → ℤ) (i j : ι) :
    (perm e d * Hᵀ) i j = d i * H j (e.symm i) := by
  have he (t : ι) : i = e t ↔ t = e.symm i := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp [perm, Matrix.mul_apply, ite_mul, he]

/-- Hᵀ itself is a sign eigenmatrix, for any (possibly nonsymmetric) Hadamard input. -/
theorem transpose_eigen (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1) :
    transform H Hᵀ = h • Hᵀ := by
  simp [transform, hg]

theorem transform_code (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1)
    (e : ι ≃ ι) (d : ι → ℤ) : transform H (code H e d) = h • (perm e d * Hᵀ) := by
  simp [transform, code, ← Matrix.mul_assoc, hg]

theorem flat_code (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1)
    (hh : SignMatrix H) (e : ι ≃ ι) (d : ι → ℤ) (hd : ∀ i, IsSign (d i)) :
    SignMatrix (code H e d) ∧
      ∀ i j, transform H (code H e d) i j = h ∨ transform H (code H e d) i j = -h := by
  constructor
  · intro i j
    rw [code_apply]
    exact sign_mul (hh _ _) (hd _)
  · intro i j
    rw [transform_code H h hg]
    simp only [Matrix.smul_apply, smul_eq_mul, perm_mul_transpose]
    rcases sign_mul (hd i) (hh j (e.symm i)) with hsign | hsign <;> simp [hsign]

omit [DecidableEq ι] in
theorem kronecker_action (H X : Matrix ι ι ℤ) (i j : ι) :
    ((H ⊗ₖ H) *ᵥ (fun p : ι × ι => X p.1 p.2)) (i,j) = transform H X i j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    transform, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tensor_gram (H : Matrix ι ι ℤ) (h : ℤ) (hg : H*Hᵀ = h • 1) :
    (H ⊗ₖ H) * (H ⊗ₖ H)ᵀ = (h*h) • 1 := by
  change (H ⊗ₖ H) * (Hᵀ ⊗ₖ Hᵀ) = _
  rw [← Matrix.mul_kronecker_mul, hg, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem tensor_sign (H : Matrix ι ι ℤ) (hh : SignMatrix H) : SignMatrix (H ⊗ₖ H) :=
  fun _ _ => sign_mul (hh _ _) (hh _ _)

def inner (X Y : Matrix ι ι ℤ) : ℤ := ∑ j, ∑ i, X i j * Y i j

private theorem row_dot (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1) (i j : ι) :
    (∑ k, H i k * H j k) = if i=j then h else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun A : Matrix ι ι ℤ => A i j) hg

section Shifts
variable [AddGroup ι]

def family (H : Matrix ι ι ℤ) (shift row : ι) := code H (Equiv.addRight shift) (H row)

theorem family_flat (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1)
    (hh : SignMatrix H) (a b : ι) : SignMatrix (family H a b) ∧
      ∀ i j, transform H (family H a b) i j = h ∨ transform H (family H a b) i j = -h :=
  flat_code H h hg hh _ _ (hh b)

/-- The h² cyclic-shift/sign choices have diagonal Gram entries h² and zero
off-diagonal entries. More generally the shifts may be in a finite group. -/
theorem family_orthogonal (H : Matrix ι ι ℤ) (h : ℤ) (hg : H * Hᵀ = h • 1)
    (a b c d : ι) :
    inner (family H a b) (family H c d) = if (a,b) = (c,d) then h*h else 0 := by
  have factor (j : ι) :
      (∑ i, family H a b i j * family H c d i j) =
        (H b (j+a) * H d (j+c)) * (if j+a=j+c then h else 0) := by
    rw [← row_dot H h hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [family, code_apply, Equiv.coe_addRight]
    ring
  unfold inner
  simp_rw [factor]
  by_cases ha : a = c
  · subst c
    simp only [if_true, ← Finset.sum_mul]
    have reindex := Equiv.sum_comp (Equiv.addRight a) (fun i => H b i * H d i)
    simp only [Equiv.coe_addRight] at reindex
    rw [reindex, row_dot H h hg]
    by_cases hb : b=d <;> simp [hb]
  · simp [ha]

end Shifts
end HadamardBent

#print axioms HadamardBent.family_orthogonal
#print axioms HadamardBent.flat_code
#print axioms HadamardBent.kronecker_action

import OMAStatements.S_mo_476959

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a
  let X : Matrix (Fin k) (Fin n) ℝ := fun i j => x (j.val + i.val)
  let r : Fin n → ℝ := X.transpose.mulVec v
  change (∑ i, v i ^ 2) = 1 → (X * X.transpose).mulVec v = a • v →
    a = ∑ j, (r j)^2 ∧ (∀ j, (r j)^2 ≤ a) ∧ (a = 0 ↔ ∀ j, r j = 0)
  intro hnorm heigen
  have hself : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hnorm
  have henergy : a = ∑ j, (r j)^2 := calc
    a = v ⬝ᵥ (a • v) := by rw [dotProduct_smul, hself, smul_eq_mul, mul_one]
    _ = v ⬝ᵥ ((X * X.transpose).mulVec v) := by rw [heigen]
    _ = r ⬝ᵥ r := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = _ := by simp only [dotProduct, sq]
  have hb (j : Fin n) : (r j)^2 ≤ a := by
    rw [henergy]
    exact single_le_sum (fun i _ => sq_nonneg (r i)) (mem_univ j)
  refine ⟨henergy, hb, ?_, ?_⟩
  · intro ha j
    have hj := hb j
    rw [ha] at hj
    nlinarith [sq_nonneg (r j)]
  · intro hz
    simpa [hz] using henergy

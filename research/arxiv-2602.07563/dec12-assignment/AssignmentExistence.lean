import AssignmentTable

namespace Assignment

noncomputable section

/-- Solve a single row from left to right. Only indices through i are used. -/
private def nextRow (k m n : ℕ) (z : ℂ) (i : ℕ) (prev : ℕ → ℂ) : ℕ → ℂ
  | 0 => (((n-k+i : ℕ) : ℂ) * prev 0) /
      (((m-0 : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-0 : ℕ) : ℂ) * z)
  | j+1 =>
    if j+1 = i then
      (z * nextRow k m n z i prev j + ((n-k+i : ℕ) : ℂ) * prev j) /
        ((n-k+i : ℕ) : ℂ)
    else
      (((n-k+i : ℕ) : ℂ) * prev (j+1) +
        (((i-(j+1)+1 : ℕ) : ℂ) * ((m-(j+1) : ℕ) : ℂ) * z * nextRow k m n z i prev j +
        ((m-(j+1) : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) * prev j)) /
      (((m-(j+1) : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-(j+1) : ℕ) : ℂ) * z)

private def build (k m n : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun _ => 1
  | i+1 => nextRow k m n z (i+1) (build k m n z i)

private theorem diag_ne {k n i : ℕ} (hn : k ≤ n) (hi : 1 ≤ i) :
    ((n-k+i : ℕ) : ℂ) ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  exact_mod_cast (show d+i ≠ 0 by omega)

/-- Forward substitution gives a table whenever the off-diagonal factors are nonzero. -/
theorem exists_table {k m n : ℕ} {z : ℂ} (hn : k ≤ n)
    (den : ∀ i, 1 ≤ i → i ≤ k → ∀ j, j < i →
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) ≠ 0) :
    ∃ L, Table k m n z L := by
  refine ⟨build k m n z, rfl, ?_, ?_⟩
  · intro i hi ik j ji
    have h := den i hi ik j ji
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero =>
        rw [build, nextRow, if_pos rfl, Nat.succ_sub_one, add_zero, mul_comm, div_mul_cancel₀ _ h]
      | succ j =>
        rw [build, nextRow, if_neg (ne_of_lt ji), if_neg (Nat.succ_ne_zero _),
          Nat.succ_sub_one, Nat.succ_sub_one, mul_comm, div_mul_cancel₀ _ h]
  · intro i hi ik
    cases i with
    | zero => omega
    | succ i =>
      rw [build, nextRow, if_pos rfl, Nat.succ_sub_one, mul_comm,
        div_mul_cancel₀ _ (diag_ne hn hi)]

/-- Every two solutions agree on the entire prescribed triangle.
Values outside the triangle are unconstrained by the recurrence. -/
theorem unique_table {k m n : ℕ} {z : ℂ} (hn : k ≤ n)
    (den : ∀ i, 1 ≤ i → i ≤ k → ∀ j, j < i →
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) ≠ 0)
    {L R : ℕ → ℕ → ℂ} (hL : Table k m n z L) (hR : Table k m n z R) :
    ∀ i, i ≤ k → ∀ j, j ≤ i → L i j = R i j := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    obtain rfl : j = 0 := by omega
    exact hL.start.trans hR.start.symm
  | succ i prev =>
    intro ik j
    have hi : 1 ≤ i+1 := by omega
    have last := prev (by omega)
    induction j with
    | zero =>
      intro _
      apply mul_left_cancel₀ (den (i+1) hi ik 0 hi)
      rw [hL.off _ hi ik 0 hi, hR.off _ hi ik 0 hi, if_pos rfl, if_pos rfl,
        Nat.succ_sub_one, last 0 (by omega)]
    | succ j left =>
      intro ji
      by_cases diag : j+1 = i+1
      · have eq : j = i := by omega
        subst j
        apply mul_left_cancel₀ (diag_ne hn hi)
        rw [hL.diag _ hi ik, hR.diag _ hi ik, Nat.succ_sub_one, left (by omega), last i le_rfl]
      · have off : j+1 < i+1 := by omega
        apply mul_left_cancel₀ (den (i+1) hi ik (j+1) off)
        rw [hL.off _ hi ik _ off, hR.off _ hi ik _ off, if_neg (Nat.succ_ne_zero _),
          if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.succ_sub_one,
          last (j+1) (by omega), left (by omega), last j (by omega)]

end
end Assignment

#print axioms Assignment.exists_table
#print axioms Assignment.unique_table


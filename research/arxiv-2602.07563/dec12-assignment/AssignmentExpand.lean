import AssignmentBasis

namespace Assignment
noncomputable section
open Finset Polynomial

def shift (a : ℕ → ℂ) (j : ℕ) := if j = 0 then 0 else a (j-1)

def keep (i : ℕ) (a : ℕ → ℂ) (j : ℕ) := if j = i then 0 else a j

def up (i : ℕ) (a : ℕ → ℂ) := shift (fun j => ((i:ℂ) - j) * a j)

def rowForce (i : ℕ) (t : ℂ) (a b : ℕ → ℂ) (j : ℕ) :=
  a j - (t * up i a j + (1 - i*t) * shift b j)

/-- At column j the preceding row contributes b(j) to the unshifted part
and b(j−1) to the shifted part. The former is zero beyond the row. -/
def rowEq (m i : ℕ) (t : ℂ) (a b : ℕ → ℂ) :=
  ∀ j, j ≤ i → ((m:ℂ) - j) * rowForce i t a b j =
    m * (t * (((i:ℂ) - j) * a j) + (1 - i*t) * keep i b j)

def polyForce (i : ℕ) (t : ℂ) (P R : ℂ[X]) :=
  P - (C t * raise i P + C (1 - i*t) * (X * R))

theorem expand_sub (i : ℕ) (a b : ℕ → ℂ) :
    expand i (fun j => a j - b j) = expand i a - expand i b := by
  simp only [expand,map_sub,sub_mul,sum_sub_distrib]

theorem expand_add (i : ℕ) (a b : ℕ → ℂ) :
    expand i (fun j => a j + b j) = expand i a + expand i b := by
  simp only [expand,map_add,add_mul,sum_add_distrib]

theorem expand_c (i : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    expand i (fun j => c * a j) = C c * expand i a := by
  simp only [expand,map_mul,mul_sum,mul_assoc]

theorem expand_shift (i : ℕ) (a : ℕ → ℂ) :
    expand i (shift a) = ∑ j ∈ range i, C (a j) * B i (j+1) := by
  unfold expand
  rw [sum_range_succ']
  simp [shift]

theorem raise_expand (i : ℕ) (a : ℕ → ℂ) :
    expand i (up i a) = raise i (expand i a) := by
  rw [up,expand_shift,expand,raise_sum,sum_range_succ]
  have c (x : ℂ) (p : ℂ[X]) : raise i (C x * p) = C x * raise i p := by
    simp only [raise,euler,derivative_C_mul]
    ring
  rw [c (a i),raise_B (le_refl i)]
  simp only [tsub_self,Nat.cast_zero,map_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  have le := (mem_range.mp hj).le
  rw [c,raise_B le,Nat.cast_sub le,map_mul]
  ring

theorem shift_prev (i : ℕ) (a : ℕ → ℂ) :
    expand (i+1) (shift a) = X * expand i a := by
  rw [expand_shift,expand,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [B,B,Nat.add_sub_add_right,pow_succ]
  ring

theorem keep_prev (i : ℕ) (a : ℕ → ℂ) :
    expand (i+1) (keep (i+1) a) = (1-X) * expand i a := by
  unfold expand
  rw [sum_range_succ,mul_sum]
  simp only [keep,if_true,map_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [if_neg lt.ne,B,B,show i+1-j = i-j+1 by omega,pow_succ (1-X : ℂ[X])]
  ring

theorem force_expand {i : ℕ} (hi : 1 ≤ i) (t : ℂ) (a b : ℕ → ℂ) :
    expand i (rowForce i t a b) = polyForce i t (expand i a) (expand (i-1) b) := by
  cases i with
  | zero => omega
  | succ k =>
    unfold rowForce polyForce
    rw [expand_sub,expand_add,expand_c,expand_c _ _ (shift b),raise_expand,shift_prev]
    rfl

/-- In monomial coordinates the principal part is diagonal. All terms
which depend on the larger dimension m enter through the index operator. -/
theorem poly_step {m i : ℕ} {t : ℂ} {a b : ℕ → ℂ} (hi : 1 ≤ i) (row : rowEq m i t a b) :
    C (m:ℂ) * (C (1 - i*t) * expand i a + C t * euler (expand i a) -
      C (1 - i*t) * expand (i-1) b) =
    indexOp i (polyForce i t (expand i a) (expand (i-1) b)) := by
  have mapped :
      expand i (fun j => (m:ℂ) * rowForce i t a b j - (j:ℂ) * rowForce i t a b j) =
      expand i (fun j => (m:ℂ) * (t * (((i:ℂ) - j) * a j) + (1 - i*t) * keep i b j)) := by
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [← sub_mul,row j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  have down : expand i (fun j => ((i:ℂ) - j) * a j) =
      C (i:ℂ) * expand i a - indexOp i (expand i a) := by
    simp only [sub_mul,expand_sub,expand_c,index_expand]
  have hold : expand i (keep i b) = (1-X) * expand (i-1) b := by
    cases i with
    | zero => omega
    | succ k => exact keep_prev k b
  rw [expand_sub,← index_expand i (rowForce i t a b),expand_c,expand_c,expand_add,expand_c,
    down,expand_c,hold,force_expand hi] at mapped
  have solved := sub_eq_iff_eq_add.mp mapped
  rw [show indexOp i (polyForce i t (expand i a) (expand (i-1) b)) =
    C (m:ℂ) * polyForce i t (expand i a) (expand (i-1) b) -
    C (m:ℂ) * (C t * (C (i:ℂ) * expand i a - indexOp i (expand i a)) +
    C (1 - i*t) * ((1-X) * expand (i-1) b)) from eq_sub_of_add_eq (by rw [add_comm]; exact solved.symm)]
  unfold polyForce indexOp
  simp only [map_sub,map_one,map_mul]
  ring

end
end Assignment

import AssignmentForcing

/-!
A change of basis for the triangular assignment recursion.
The degree i row uses y^j (1-y)^(i-j), without binomial factors.
-/
namespace Assignment
noncomputable section
open Finset Polynomial

def B (i j : ℕ) : ℂ[X] := X^j * (1-X)^(i-j)

def euler (p : ℂ[X]) := X * derivative p

def raise (i : ℕ) (p : ℂ[X]) := X * (C (i:ℂ) * p - euler p)

def indexOp (i : ℕ) (p : ℂ[X]) := euler p + raise i p

def expand (i : ℕ) (a : ℕ → ℂ) := ∑ j ∈ range (i+1), C (a j) * B i j

theorem euler_pow (j : ℕ) : euler (X^j) = C (j:ℂ) * X^j := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler,derivative_X_pow_succ,pow_succ,Nat.cast_succ]; ring

theorem euler_B {i j : ℕ} (hj : j ≤ i) :
    euler (B i j) = C (j:ℂ) * B i j - C (((i-j:ℕ):ℂ)) * B i (j+1) := by
  have hx : X * derivative (X^j : ℂ[X]) = C (j:ℂ) * X^j := euler_pow j
  rw [B,euler,derivative_mul,mul_add,← mul_assoc,hx]
  by_cases eq : j=i
  · subst i
    simp [B]
  · have diff : i-j = (i-(j+1))+1 := by omega
    rw [diff,derivative_pow_succ,derivative_sub,derivative_one,derivative_X]
    unfold B
    rw [pow_succ X j,Nat.cast_add,Nat.cast_one]
    ring

theorem raise_B {i j : ℕ} (hj : j ≤ i) :
    raise i (B i j) = C (((i-j:ℕ):ℂ)) * B i (j+1) := by
  rw [raise,euler_B hj]
  have split : C (i:ℂ) = C (j:ℂ) + (C (((i-j:ℕ):ℂ)) : ℂ[X]) := by
    rw [← map_add, Nat.cast_sub hj]; congr 1; ring
  rw [split]
  by_cases eq : j=i
  · subst i
    simp
  · have diff : i-j = (i-(j+1))+1 := by omega
    unfold B
    rw [diff,pow_succ X j,pow_succ (1-X : ℂ[X]) (i-(j+1))]
    ring

theorem index_B {i j : ℕ} (hj : j ≤ i) :
    indexOp i (B i j) = C (j:ℂ) * B i j := by
  rw [indexOp,euler_B hj,raise_B hj]; ring

theorem index_sum {α : Type} (s : Finset α) (f : α → ℂ[X]) (i : ℕ) :
    indexOp i (∑ j ∈ s, f j) = ∑ j ∈ s, indexOp i (f j) := by
  simp only [indexOp,raise,euler,derivative_sum,mul_sub,mul_sum,sum_sub_distrib,sum_add_distrib]

theorem raise_sum {α : Type} (s : Finset α) (f : α → ℂ[X]) (i : ℕ) :
    raise i (∑ j ∈ s, f j) = ∑ j ∈ s, raise i (f j) := by
  simp only [raise,euler,derivative_sum,mul_sub,mul_sum,sum_sub_distrib]

theorem index_expand (i : ℕ) (a : ℕ → ℂ) :
    indexOp i (expand i a) = expand i (fun j => j * a j) := by
  unfold expand
  rw [index_sum]
  apply sum_congr rfl
  intro j hj
  have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have c (x : ℂ) (p : ℂ[X]) : indexOp i (C x * p) = C x * indexOp i p := by
    simp only [indexOp,raise,euler,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  rw [c,index_B le,map_mul]
  ring

theorem degree_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).natDegree ≤ i := by
  unfold expand
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h : (1-X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold B
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  exact (Nat.add_le_add_left ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ h)) _).trans
    (by omega)

theorem zero_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).coeff 0 = a 0 := by
  rw [coeff_zero_eq_eval_zero,expand,eval_finsetSum,sum_eq_single_of_mem 0 (by simp)]
  · simp [B]
  · intro j _ ne
    simp [B,zero_pow ne]

theorem one_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).eval 1 = a i := by
  rw [expand,eval_finsetSum,sum_eq_single_of_mem i (by simp)]
  · simp [B]
  · intro j hj ne
    have lt := mem_range.mp hj
    have diff : i-j ≠ 0 := by omega
    simp [B,zero_pow diff]

end
end Assignment

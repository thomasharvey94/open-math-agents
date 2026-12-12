import AssignmentExpand

namespace Assignment
noncomputable section
open Finset Polynomial

theorem coeff_euler (p : ℂ[X]) (r : ℕ) : (euler p).coeff r = r * p.coeff r := by
  cases r with
  | zero => simp [euler]
  | succ r =>
    rw [euler,coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem coeff_raise (i r : ℕ) (p : ℂ[X]) :
    (raise i p).coeff (r+1) = ((i:ℂ) - r) * p.coeff r := by
  rw [raise,coeff_X_mul,coeff_sub,coeff_C_mul,coeff_euler]
  ring

theorem coeff_indexOp (i r : ℕ) (p : ℂ[X]) :
    (indexOp i p).coeff (r+1) = ((r+1:ℕ):ℂ) * p.coeff (r+1) +
      ((i:ℂ) - r) * p.coeff r := by
  rw [indexOp,coeff_add,coeff_euler,coeff_raise]

def monomials (P : ℕ → ℂ[X]) (i r : ℕ) := (P i).coeff r

def ratio (t : ℕ → ℂ) (i : ℕ) := (i:ℂ) * t i

theorem coeff_force {i : ℕ} (hi : 1 ≤ i) (t : ℕ → ℂ) (P : ℕ → ℂ[X]) (r : ℕ) :
    (polyForce i (t i) (P i) (P (i-1))).coeff r =
      forcing (ratio t) (monomials P) i r := by
  cases r with
  | zero => simp [forcing,monomials,polyForce,raise]
  | succ r =>
    have ip : (i:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hi)
    simp only [polyForce,coeff_sub,coeff_add,coeff_C_mul,coeff_raise,coeff_X_mul,
      forcing,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,ratio,monomials]
    field_simp

theorem coefficient_step {m i : ℕ} {t : ℕ → ℂ} {a : ℕ → ℕ → ℂ}
    (hi : 1 ≤ i) (row : rowEq m i (t i) (a i) (a (i-1))) :
    let u := monomials (fun j => expand j (a j))
    let q := ratio t
    ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
        (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1) := by
  intro u q r hr le
  cases r with
  | zero => omega
  | succ r =>
    have ip : (i:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hi)
    let P := fun j => expand j (a j)
    have raw := congrArg (fun p : ℂ[X] => p.coeff (r+1)) (poly_step hi row)
    rw [coeff_C_mul,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_euler,coeff_C_mul,
      coeff_indexOp,coeff_force hi t P,coeff_force hi t P] at raw
    rw [Nat.succ_sub_one,show i-(r+1)+1 = i-r by omega,Nat.cast_sub (by omega : r ≤ i)]
    change (m:ℂ) * ((1 - ratio t i + ratio t i * (↑(r+1:ℕ):ℂ) / (i:ℂ)) *
      (P i).coeff (r+1) - (1 - ratio t i) * (P (i-1)).coeff (r+1)) = _
    convert raw using 1
    unfold ratio P
    field_simp

theorem monomial_end (i : ℕ) (a : ℕ → ℕ → ℂ) :
    (∑ j ∈ range (i+1), monomials (fun l => expand l (a l)) i j) = a i i := by
  have ev := eval_eq_sum_range' (Nat.lt_succ_of_le (degree_expand i (a i))) (1:ℂ)
  simpa [monomials,one_expand] using ev.symm

end
end Assignment

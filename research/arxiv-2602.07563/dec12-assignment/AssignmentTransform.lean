import AssignmentCoeff
import AssignmentScale
import AssignmentStability

/-!
# A polynomial threshold for the zero-free disk in random assignment

For Wästlund's triangular recursion, if m ≥ 8 k³ and n ≥ k, the final
entry is nonzero throughout |z| < mn/k. The basis transformation has no
poles except the row factors already known to be nonzero in this disk.
-/
namespace Assignment
open Finset Polynomial
variable {k m n : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}

theorem ratio_bound (km : k ≤ m) (kn : k ≤ n) (hz : ‖z‖ < (m:ℝ)*n/k)
    (i : ℕ) (hi : 1 ≤ i) (ik : i ≤ k) : ‖ratio (rate k m n z) i‖ < 1 := by
  have ip : 0 < (i:ℝ) := by positivity
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have dp : 0 < ((n-k+i:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-k+i)
  have product : (i:ℝ)*n ≤ (k:ℝ)*((n-k+i:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub kn]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (i:ℝ) ≤ k by exact_mod_cast ik))
      (sub_nonneg.mpr (show (k:ℝ) ≤ n by exact_mod_cast kn))]
  simp only [ratio,rate,norm_mul,norm_div,Complex.norm_natCast]
  rw [← mul_div_assoc,div_lt_one (mul_pos mp dp)]
  calc
    _ < (i:ℝ)*((m:ℝ)*n/k) := mul_lt_mul_of_pos_left hz ip
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ kp]
      nlinarith [mul_le_mul_of_nonneg_left product mp.le]

theorem constant_preserved {m i : ℕ} {t : ℕ → ℂ} {a b : ℕ → ℂ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (h : ‖ratio t i‖ < 1)
    (row : rowEq m i (t i) a b) (hb : b 0 = 1) : a 0 = 1 := by
  have d : 1 - (i:ℂ)*t i ≠ 0 := by
    intro eq
    have bad : ratio t i = 1 := (sub_eq_zero.mp eq).symm
    simp [bad] at h
  have eq := row 0 (Nat.zero_le _)
  simp [rowForce,up,shift,keep,show 0 ≠ i by omega,hb] at eq
  apply mul_left_cancel₀ d
  have moved := eq.resolve_right (by omega)
  linear_combination moved

theorem Table.constant_term (tab : Table k m n z L)
    (km : k ≤ m) (kn : k ≤ n) (hz : ‖z‖ < (m:ℝ)*n/k) (i : ℕ) (le : i ≤ k) :
    scaled m (rate k m n z) L i 0 = 1 := by
  induction i with
  | zero => simp [scaled,scale,tab.start]
  | succ i ih =>
    have hi : 1 ≤ i+1 := by omega
    exact constant_preserved (by omega : 1 ≤ m) hi (ratio_bound km kn hz _ hi le)
      (tab.row km hi le) (ih (by omega))

/-- Full-disk nonvanishing for every matching size at a polynomial threshold. -/
theorem Table.wide (tab : Table k m n z L) (hk : 1 ≤ k) (km : k ≤ m)
    (kn : k ≤ n) (hm : 8*k^3 ≤ m) (hz : ‖z‖ < (m:ℝ)*n/k) : L k k ≠ 0 := by
  let t := rate k m n z
  let a := scaled m t L
  let u := monomials (fun i => expand i (a i))
  have uz : ∀ i, i ≤ k → u i 0 = 1 :=
    fun i le => (zero_expand i (a i)).trans (tab.constant_term km kn hz i le)
  have deg : ∀ i r, i < r → u i r = 0 :=
    fun i r hr => natDegree_le_iff_coeff_eq_zero.mp (degree_expand i (a i)) r hr
  have end_ne : a k k ≠ 0 := by
    rw [← monomial_end k a]
    exact stable hk hm (ratio t) (ratio_bound km kn hz) u uz deg
      (fun i hi ik => coefficient_step hi (tab.row km hi ik))
  intro zero
  apply end_ne
  simp [a,scaled,zero]

end Assignment

#print axioms Assignment.Table.wide

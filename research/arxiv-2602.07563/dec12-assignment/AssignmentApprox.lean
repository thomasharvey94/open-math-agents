import AssignmentTransform

/-! A quantitative error bound for replacing a full table by the product of
the row factors. It applies on the whole open disk, with no integrals. -/
namespace Assignment
open Finset Polynomial

noncomputable def growth (m k : ℕ) : ℝ :=
  ((m:ℝ)+2*(k:ℝ)^2) / ((m:ℝ)-2*(k:ℝ)^2)

theorem Table.error {k m n : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}
    (tab : Table k m n z L) (km : k ≤ m) (kn : k ≤ n)
    (hm : 2*k^2 < m) (hz : ‖z‖ < (m:ℝ)*n/k) :
    ‖scale (rate k m n z) k * L k k - 1‖ ≤ (growth m k)^k - 1 := by
  let t := rate k m n z
  let a := scaled m t L
  let u := monomials (fun i => expand i (a i))
  have uz : ∀ i, i ≤ k → u i 0 = 1 :=
    fun i le => (zero_expand i (a i)).trans (tab.constant_term km kn hz i le)
  have deg : ∀ i r, i < r → u i r = 0 :=
    fun i r hr => natDegree_le_iff_coeff_eq_zero.mp (degree_expand i (a i)) r hr
  have pos : (0:ℝ) < m-2*(k:ℝ)^2 := sub_pos.mpr (by exact_mod_cast hm)
  have gp : 0 ≤ growth m k := by unfold growth; positivity
  have grow (i : ℕ) (ik : i ≤ k) : energy k u i + 1 ≤ growth m k ^ i := by
    induction i with
    | zero => simp [energy,tail]
    | succ i ih =>
      have hi : 1 ≤ i+1 := Nat.succ_pos _
      have e := row_energy hi ik (ratio t) (ratio_bound km kn hz _ hi ik) u uz deg
        (coefficient_step hi (tab.row km hi ik))
      rw [Nat.add_sub_cancel] at e
      rw [pow_succ,mul_comm]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) gp)
      rw [growth,div_mul_eq_mul_div,le_div_iff₀ pos]
      linarith only [e]
  have kp : 0 < (k:ℝ) := by
    by_contra! h
    have hk : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 by linarith [Nat.cast_nonneg (α:=ℝ) k])
    rw [hk,Nat.cast_zero,div_zero] at hz
    exact (not_lt.mpr (norm_nonneg _)) hz
  have last := grow k le_rfl
  rw [energy,tail,radius_eq k (by exact_mod_cast (show 0 < (k:ℝ) from kp)),div_self kp.ne'] at last
  simp only [mass,one_pow,mul_one] at last
  have h := norm_sum_le (range k) (fun j => u k (j+1))
  have identity : scale (rate k m n z) k * L k k - 1 = ∑ j ∈ range k, u k (j+1) := by
    have g : (∑ j ∈ range (k+1), u k j) = a k k := monomial_end k a
    rw [sum_range_succ',uz _ le_rfl] at g
    rw [eq_sub_iff_add_eq.mpr g]
    simp [a,t,scaled]
  rw [identity]
  exact h.trans (by linarith only [last])

theorem Table.of_growth {k m n : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}
    (tab : Table k m n z L) (km : k ≤ m) (kn : k ≤ n)
    (hm : 2*k^2 < m) (small : growth m k ^ k < 2)
    (hz : ‖z‖ < (m:ℝ)*n/k) : L k k ≠ 0 := by
  intro zero
  have h := tab.error km kn hm hz
  rw [zero,mul_zero,zero_sub,norm_neg,norm_one] at h
  linarith

end Assignment
#print axioms Assignment.Table.error
#print axioms Assignment.Table.of_growth

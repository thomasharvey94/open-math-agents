import AssignmentForcing
namespace Assignment
open Finset

noncomputable def mass (R : ℝ) (f : ℕ → ℂ) (r : ℕ) := ‖f r‖ * R ^ r
noncomputable def tail (R : ℝ) (f : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range i, mass R f (j+1)
noncomputable def total (R : ℝ) (f : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range (i+1), mass R f j

variable {i : ℕ} {R : ℝ} {f : ℕ → ℂ}

theorem positive_mass (hR : 0 ≤ R) (f : ℕ → ℂ) (r : ℕ) : 0 ≤ mass R f r :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

theorem total_eq (R : ℝ) (hf : f 0 = 1) (i : ℕ) : total R f i = tail R f i + 1 := by
  unfold total tail
  rw [sum_range_succ']
  simp [mass,hf]

theorem total_le {S : ℝ} (f : ℕ → ℂ) (hR : 0 ≤ R) (hs : R ≤ S) (i : ℕ) :
    total R f i ≤ total S f i := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hs _) (norm_nonneg _)

theorem total_prev (hi : 1 ≤ i) (h : f i = 0) (R : ℝ) :
    total R f i = total R f (i-1) := by
  unfold total
  rw [Nat.sub_add_cancel hi,sum_range_succ]
  simp [mass,h]

theorem transfer_le (hR : 1 ≤ R) (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range i, (((j+1:ℕ):ℝ) * mass R f (j+1) +
        ((i-j:ℕ):ℝ) * R * mass R f j)) ≤ (i:ℝ)*R*total R f i := by
  rw [sum_add_distrib]
  have first : (∑ j ∈ range i, ((j+1:ℕ):ℝ) * mass R f (j+1)) =
      ∑ j ∈ range (i+1), (j:ℝ) * mass R f j := by
    rw [sum_range_succ']
    simp
  have second : (∑ j ∈ range i, ((i-j:ℕ):ℝ) * R * mass R f j) =
      ∑ j ∈ range (i+1), ((i-j:ℕ):ℝ) * R * mass R f j := by
    rw [sum_range_succ]
    simp
  rw [first,second,← sum_add_distrib,total,mul_sum]
  apply sum_le_sum
  intro j hj
  have le : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_sub le,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (positive_mass (by linarith) _ _)
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem forcing_part {q : ℕ → ℂ} {u : ℕ → ℕ → ℂ} (hi : 1 ≤ i)
    (hq : ‖q i‖ ≤ 1) (hR : 0 ≤ R) {j : ℕ} (hj : j < i) :
    mass R (forcing q u i) (j+1) ≤ mass R (u i) (j+1) +
      R * mass R (u i) j + 2*R*mass R (u (i-1)) j := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (j:ℝ) / i ≤ 1 := (div_le_one hi').mpr (by exact_mod_cast hj.le)
  have hq' : ‖1 - q i‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) (q i)
    rw [norm_one] at h
    linarith
  have bound : ‖q i * (1 - (j:ℂ)/i)‖ ≤ 1 := by
    rw [norm_mul,show (1 - (j:ℂ)/i) = ↑(1 - (j:ℝ)/i) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hj')]
    exact mul_le_one₀ hq (by linarith) (by linarith [show 0 ≤ (j:ℝ)/i by positivity])
  have h : ‖forcing q u i (j+1)‖ ≤ ‖u i (j+1)‖ + (1*‖u i j‖ + 2*‖u (i-1) j‖) := by
    simp only [forcing,Nat.add_one_ne_zero,ite_false,add_tsub_cancel_right]
    apply le_trans (norm_sub_le _ _)
    apply add_le_add le_rfl
    apply le_trans (norm_add_le _ _)
    rw [norm_mul _ (u i j),norm_mul _ (u (i-1) j)]
    exact add_le_add (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))
  unfold mass
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg hR _))
  rw [pow_succ]
  exact le_of_eq (by ring)

end Assignment

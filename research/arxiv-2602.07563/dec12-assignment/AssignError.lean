import AssignRow

namespace Assignment
open Finset
variable {k i : ℕ} {q : ℕ → ℂ} {u : ℕ → ℕ → ℂ}

noncomputable def energy (k : ℕ) (u : ℕ → ℕ → ℂ) (i : ℕ) :=
  tail (radius k i) (u i) i

theorem forcing_total (hi : 1 ≤ i) (ik : i ≤ k)
    (hq : ‖q i‖ ≤ 1) (uz : ∀ j, j ≤ k → u j 0 = 1) :
    total (radius k i) (forcing q u i) i ≤
       2 * radius k i * (2 + energy k u i + energy k u (i-1)) := by
  let R := radius k i
  have hr : 1 ≤ R := by
    unfold R
    rw [radius_eq k hi]
    exact (one_le_div (by positivity : 0 < (i:ℝ))).mpr (by exact_mod_cast ik)
  have hp : 0 ≤ R := by linarith
  have fu : forcing q u i 0 = 1 := by simp [forcing,uz _ ik]
  have step : tail R (forcing q u i) i ≤ tail R (u i) i +
      R * (∑ j ∈ range i, mass R (u i) j) + 2*R * (∑ j ∈ range i, mass R (u (i-1)) j) := by
    unfold tail
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun _ hj => forcing_part hi hq hp (mem_range.mp hj))
  have first : (∑ j ∈ range i, mass R (u i) j) ≤ energy k u i + 1 := by
    change _ ≤ tail R (u i) i + 1
    rw [← total_eq _ (uz _ ik),total,sum_range_succ]
    exact le_add_of_nonneg_right (positive_mass hp _ _)
  have second : (∑ j ∈ range i, mass R (u (i-1)) j) ≤ energy k u (i-1) + 1 := by
    have zb := uz (i-1) (by omega)
    rw [energy,← total_eq _ zb]
    apply le_trans _ (total_le (u (i-1)) hp (radius_mono k (show i-1 ≤ i by omega)) (i-1))
    rw [total,Nat.sub_add_cancel hi]
  have nn : 0 ≤ tail R (u i) i := sum_nonneg (fun _ _ => positive_mass hp _ _)
  rw [total_eq _ fu]
  have a := mul_le_mul_of_nonneg_left first hp
  have b := mul_le_mul_of_nonneg_left second (show 0 ≤ 2*R by positivity)
  have c := mul_le_mul_of_nonneg_right hr (show 0 ≤ tail R (u i) i + 1 by linarith)
  change tail R (forcing q u i) i + 1 ≤ 2*R*(2 + energy k u i + energy k u (i-1))
  change _ ≤ R * (tail R (u i) i + 1) at a
  change _ ≤ 2*R*(2 + tail R (u i) i + energy k u (i-1))
  linarith only [step,a,b,c]

noncomputable def diff (f : ℕ → ℂ) (i j : ℕ) :=
  ((j+1:ℕ):ℂ) * f (j+1) + ((i-j:ℕ):ℂ) * f j

theorem diff_sum (f : ℕ → ℂ) (hi : 1 ≤ i) (ik : i ≤ k) :
    (∑ j ∈ range i, ‖diff f i j‖ * radius k i ^ (j+1)) ≤
      (k:ℝ)*total (radius k i) f i := by
  have hr : 1 ≤ radius k i := by
    rw [radius_eq k hi]
    exact (one_le_div (by positivity : 0 < (i:ℝ))).mpr (by exact_mod_cast ik)
  have h := transfer_le hr i f
  rw [mul_radius k hi] at h
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  unfold diff
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (by linarith) _))
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  unfold mass
  rw [pow_succ]
  exact le_of_eq (by ring)

end Assignment

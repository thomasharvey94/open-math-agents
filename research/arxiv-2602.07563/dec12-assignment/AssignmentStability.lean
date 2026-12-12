import AssignError

namespace Assignment
open Finset

theorem row_energy {k m i : ℕ} (hi : 1 ≤ i) (ik : i ≤ k)
    (q : ℕ → ℂ) (hq : ‖q i‖ < 1)
    (u : ℕ → ℕ → ℂ) (uz : ∀ j, j ≤ k → u j 0 = 1) (deg : ∀ i r, i < r → u i r = 0)
    (step : ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
      (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1)) :
    (m:ℝ) * energy k u i ≤ (m:ℝ) * energy k u (i-1) +
      2 * (k:ℝ)^2 * (2 + energy k u i + energy k u (i-1)) := by
  let F := forcing q u i
  have top : u (i-1) i = 0 := deg _ _ (by omega)
  have local_step : ∀ j ∈ range i, (m:ℝ) * mass (radius k i) (u i) (j+1) ≤
      (m:ℝ) * mass (radius k (i-1)) (u (i-1)) (j+1) +
      (i:ℝ) * (‖diff F i j‖ * radius k i ^ (j+1)) := by
    intro j hj
    have lt := mem_range.mp hj
    apply step_bound hi (by omega) lt (q i) hq.le _ _ top
    unfold diff F
    simpa only [show i-(j+1)+1 = i-j by omega,Nat.add_sub_cancel] using
      step (j+1) (by omega) lt
  have h := sum_le_sum local_step
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at h
  have stop : tail (radius k (i-1)) (u (i-1)) i = energy k u (i-1) := by
    unfold energy tail
    conv_lhs => arg 1; rw [show i = (i-1)+1 by omega]
    rw [sum_range_succ]
    simp [Nat.sub_add_cancel hi,mass,top]
  have h' : (m:ℝ) * energy k u i ≤ (m:ℝ) * energy k u (i-1) +
      (i:ℝ)*((k:ℝ)*total (radius k i) F i) := by
    rw [← stop]
    exact le_trans h (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (diff_sum F hi ik) (by positivity)))
  refine le_trans h' (add_le_add le_rfl ?_)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (forcing_total hi ik hq.le uz)
      (Nat.cast_nonneg (α:=ℝ) k)) (Nat.cast_nonneg (α:=ℝ) i))
  calc
    _ = 2 * (k:ℝ) * (i * radius k i) * (2 + energy k u i + energy k u (i-1)) := by ring
    _ ≤ 2 * (k:ℝ)^2 * (2 + energy k u i + energy k u (i-1)) := by
      rw [mul_radius k hi,pow_two,← mul_assoc]

theorem next_energy {e f : ℝ} {k m i : ℕ} (hk : 1 ≤ k) (hm : 8*k^3 ≤ m)
    (ik : i ≤ k) (hi : 1 ≤ i) (prev : f ≤ ((i-1:ℕ):ℝ) / k)
    (step : (m:ℝ)*e ≤ (m:ℝ)*f + 2*(k:ℝ)^2*(2+e+f)) :
    e < (i:ℝ)/k := by
  have kp : (0:ℝ) < k := by positivity
  have low : 8*(k:ℝ)^3 ≤ m := by exact_mod_cast hm
  rw [Nat.cast_sub hi,Nat.cast_one,le_div_iff₀ kp] at prev
  rw [lt_div_iff₀ kp]
  by_contra! bad
  have small : (i:ℝ) ≤ k := by exact_mod_cast ik
  have gap : 0 ≤ e-f := by
    apply nonneg_of_mul_nonneg_left _ kp
    linarith
  have t := mul_le_mul_of_nonneg_right low gap
  have s : 0 ≤ (k:ℝ)^2 * (2+e+f - 4*(k:ℝ)*(e-f)) := by linarith only [step,t]
  have z := nonneg_of_mul_nonneg_right s (by positivity : 0 < (k:ℝ)^2)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have gap' : 0 ≤ e*k-f*k-1 := by linarith
  nlinarith only [prev,small,mul_nonneg (show 0 ≤ (4:ℝ)*k-1 by linarith) gap',
    mul_nonneg kp.le z]

theorem stable {k m : ℕ} (hk : 1 ≤ k) (hm : 8*k^3 ≤ m)
    (q : ℕ → ℂ) (hq : ∀ i, 1 ≤ i → i ≤ k → ‖q i‖ < 1)
    (u : ℕ → ℕ → ℂ) (uz : ∀ i, i ≤ k → u i 0 = 1)
    (deg : ∀ i r, i < r → u i r = 0)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
      (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1)) :
    (∑ j ∈ range (k+1), u k j) ≠ 0 := by
  have grow (i : ℕ) (hi : 1 ≤ i) (ik : i ≤ k)
      (prev : energy k u (i-1) ≤ ((i-1:ℕ):ℝ) / k) : energy k u i < (i:ℝ)/k :=
    next_energy hk hm ik hi prev (row_energy hi ik q (hq i hi ik) u uz deg (step i hi ik))
  have ind (i : ℕ) (ik : i ≤ k) : energy k u i ≤ (i:ℝ)/k := by
    induction i with
    | zero => simp [energy,tail]
    | succ i ih => exact (grow _ (by omega) ik (ih (by omega))).le
  have last := grow k hk le_rfl (ind _ (by omega))
  have kp : (k:ℝ) ≠ 0 := by positivity
  rw [energy,tail,radius_eq k hk,div_self kp] at last
  simp only [mass,one_pow,mul_one] at last
  have lt : ‖∑ j ∈ range k, u k (j+1)‖ < 1 :=
    lt_of_le_of_lt (norm_sum_le _ _) last
  rw [sum_range_succ',uz k le_rfl]
  intro eq
  rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_one] at lt
  exact (lt_irrefl _ lt)

end Assignment
#print axioms Assignment.stable

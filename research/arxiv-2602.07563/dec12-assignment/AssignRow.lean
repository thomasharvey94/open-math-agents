import AssignScalar
import AssignMass

namespace Assignment
open Finset

noncomputable def radius (k i : ℕ) := (k:ℝ) / (max i 1:ℕ)
theorem radius_eq {i : ℕ} (k : ℕ) (hi : 1 ≤ i) : radius k i = (k:ℝ) / i := by
  rw [radius,max_eq_left hi]

theorem radius_mono {i j : ℕ} (k : ℕ) (h : i ≤ j) : radius k j ≤ radius k i := by
  unfold radius
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast max_le_max h (le_refl (1:ℕ))
theorem mul_radius {i : ℕ} (k : ℕ) (hi : 1 ≤ i) : (i:ℝ)*radius k i = k := by
  rw [radius_eq k hi,mul_div_cancel₀ _ (by positivity)]

theorem propagate {k i r : ℕ} (hi : 1 ≤ i) (prev : ℕ → ℂ) (top : prev i = 0)
    (hr : 1 ≤ r) (le : r ≤ i) :
    (1+(r:ℝ)/i) * mass (radius k i) prev r ≤ mass (radius k (i-1)) prev r := by
  by_cases eq : r = i
  · simp [eq,mass,top]
  have lit : 1 ≤ i-1 := by omega
  let a : ℝ := (i-1:ℕ) / (i:ℝ)
  have hp : (0:ℝ) < i := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have shrink : a * (1+1/(i:ℝ)) ≤ 1 := by
    unfold a
    rw [Nat.cast_sub hi,Nat.cast_one]
    field_simp
    nlinarith
  have h := decay ha (by positivity : 0 ≤ 1/(i:ℝ)) shrink r
  rw [mul_one_div] at h
  have scale : radius k i = a * radius k (i-1) := by
    rw [radius_eq k hi,radius_eq k lit]
    unfold a
    have h0 : (0:ℝ) < ↑(i-1:ℕ) := by positivity
    field_simp
  unfold mass
  rw [scale,mul_pow]
  have h0 : 0 ≤ radius k (i-1) := by unfold radius; positivity
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ ‖prev r‖ * radius k (i-1)^r by positivity)
  linarith only [h1]

theorem step_bound {k i m r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (le : r ≤ i)
    (q : ℂ) (hq : ‖q‖ ≤ 1) (cur prev : ℕ → ℂ) (top : prev i = 0)
    (err : ℂ) (eq : (m:ℂ) * ((1 - q + q * r / i) * cur r - (1 - q) * prev r) = err) :
    (m:ℝ) * mass (radius k i) cur r ≤ (m:ℝ) * mass (radius k (i-1)) prev r +
      (i:ℝ) * (‖err‖ * radius k i ^ r) := by
  let d := (1 - q + q * r / i)
  have ip : (0:ℝ) < i := by positivity
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ri : (r:ℝ)/i ≤ 1 := (div_le_one ip).mpr (by exact_mod_cast le)
  obtain ⟨lower,upper⟩ := row_diag q hq (by positivity : 0 ≤ (r:ℝ)/i) ri
  rw [show 1-q+q*↑((r:ℝ)/i) = d by unfold d; push_cast; ring] at lower upper
  have h1 : 1 ≤ ‖d‖ * (i:ℝ) := rp.trans ((div_le_iff₀ ip).mp lower)
  have h2 : 0 < ‖d‖ := by nlinarith
  have ia : (m:ℝ)*(‖d‖*‖cur r‖) ≤ ‖err‖ + (m:ℝ)*(‖1-q‖*‖prev r‖) := by
    have aux : (m:ℂ) * (d * cur r) = err + (m:ℂ) * ((1-q)*prev r) := by
      rw [← eq]; unfold d; ring
    have h := norm_add_le err ((m:ℂ)*((1-q)*prev r))
    rwa [← aux,norm_mul,norm_mul d,norm_mul (m:ℂ),norm_mul (1-q),Complex.norm_natCast] at h
  have rs : 0 ≤ radius k i := by unfold radius; positivity
  have prevbound : ‖1-q‖ * mass (radius k i) prev r ≤
      ‖d‖ * mass (radius k (i-1)) prev r := by
    apply le_trans (mul_le_mul_of_nonneg_right upper (positive_mass rs _ _))
    rw [mul_comm _ ‖d‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (propagate hi prev top hr le) h2.le
  apply le_of_mul_le_mul_left _ h2
  have h3 := mul_le_mul_of_nonneg_right ia (pow_nonneg rs r)
  have h4 := mul_le_mul_of_nonneg_left prevbound (Nat.cast_nonneg (α:=ℝ) m)
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ‖err‖ * radius k i ^ r by positivity)
  unfold mass at *
  linarith only [h3,h4,h5]
end Assignment

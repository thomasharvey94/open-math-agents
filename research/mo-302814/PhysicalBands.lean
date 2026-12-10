import OMAStatements.S_mo_302814
import Mathlib.Tactic

open Real MeasureTheory Finset OMA.S_mo_302814

namespace RodObs.PhysicalBands

private theorem sine_inner (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∫ x in 0..π, sin ((k:ℝ)*x) * sin ((l:ℝ)*x)) =
      if k = l then π / 2 else 0 := by
  by_cases he : k = l
  · subst l
    simp only [← sq]
    rw [intervalIntegral.integral_comp_mul_left (fun z => sin z^2) (by exact_mod_cast hk.ne'),
      integral_sin_sq]
    simp [Real.sin_nat_mul_pi, smul_eq_mul]
    field_simp
  rw [if_neg he]
  have c (q : ℝ) (hq : q ≠ 0) (hs : sin (q*π) = 0) :
      (∫ x in 0..π, cos (q*x)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos hq, integral_cos]
    simp [hs]
  have cm := c ((k:ℝ)-l) (sub_ne_zero.mpr (by exact_mod_cast he))
    (by simp [sub_mul, sin_sub, sin_nat_mul_pi])
  have cp := c ((k:ℝ)+l) (by positivity) (by simp [add_mul, sin_add, sin_nat_mul_pi])
  have split (x : ℝ) : sin ((k:ℝ)*x) * sin ((l:ℝ)*x) =
      (2:ℝ)⁻¹ * (cos (((k:ℝ)-l)*x) - cos (((k:ℝ)+l)*x)) := by
    rw [sub_mul, add_mul, cos_add, cos_sub]; ring
  simp_rw [split]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ => cos (((k:ℝ)-l)*x))).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun x : ℝ => cos (((k:ℝ)+l)*x))).intervalIntegrable ..),
    cm, cp]
  ring

/-- Spatial Parseval identity in the unnormalized sine basis on the finite rod. -/
theorem parseval (N : ℕ) (c : Fin (N+1) → ℝ) :
    (∫ x in 0..π, (∑ i, c i * sin (((i.val+1:ℕ):ℝ)*x))^2) =
      π/2 * ∑ i, (c i)^2 := by
  let f (i : Fin (N+1)) (x : ℝ) := c i * sin (((i.val+1:ℕ):ℝ)*x)
  change (∫ x in 0..π, (∑ i, f i x)^2) = _
  have expand (x : ℝ) : (∑ i, f i x)^2 = ∑ i, ∑ j, f i x * f j x := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have int (i j : Fin (N+1)) : IntervalIntegrable (fun x => f i x * f j x) volume 0 π :=
    (by dsimp [f]; fun_prop : Continuous (fun x => f i x * f j x)).intervalIntegrable ..
  have pair (i j : Fin (N+1)) : (∫ x in 0..π, f i x * f j x) =
      if j = i then π/2 * (c i)^2 else 0 := by
    have commute (x : ℝ) : f i x * f j x =
        (c i * c j) * (sin (((i.val+1:ℕ):ℝ)*x) * sin (((j.val+1:ℕ):ℝ)*x)) := by
      dsimp [f]; ring
    simp_rw [commute]
    rw [intervalIntegral.integral_const_mul, sine_inner _ _ (by omega) (by omega)]
    by_cases h : j = i
    · subst j; simp; ring
    · have ne : i.val ≠ j.val := fun h' => h (Fin.ext h'.symm)
      simp [ne, h]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (by dsimp [f]; fun_prop : Continuous (fun x => ∑ j, f i x * f j x)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => int _ j), pair]
  simp [Finset.mul_sum]

/-- The actual physical integral of a finite sum of heat solutions at any time. -/
theorem energy_of_sum (N : ℕ) (u : Fin (N+1) → ℝ) (T t : ℝ) :
    (∫ x in 0..π, (∑ i, mode (i.val+1) (u i) T x t)^2) = π/2 * bandEnergy u T t := by
  let c (i : Fin (N+1)) := u i * exp (((i.val+1:ℕ):ℝ)^2*(t-T))
  have h (x : ℝ) (i : Fin (N+1)) : mode (i.val+1) (u i) T x t =
      c i * sin (((i.val+1:ℕ):ℝ)*x) := by dsimp [mode, c]; ring
  simp_rw [h]
  rw [parseval]
  unfold bandEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [c]
  rw [mul_pow, sq (rexp _), ← Real.exp_add]
  congr 2
  ring

/-- The actual whole-rod spacetime observation of a finite sum, with cross terms integrated. -/
theorem observation_of_sum (N : ℕ) (u : Fin (N+1) → ℝ) (T a b : ℝ) :
    (∫ t in a..b, ∫ x in 0..π, (∑ i, mode (i.val+1) (u i) T x t)^2) =
      π/2 * bandObs u T a b := by
  simp_rw [energy_of_sum]
  rw [intervalIntegral.integral_const_mul]
  unfold bandEnergy bandObs W
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (by fun_prop : Continuous (fun t : ℝ => (u i)^2 * exp (2 * ((i.val+1:ℕ):ℝ)^2*(t-T)))).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul]

end RodObs.PhysicalBands

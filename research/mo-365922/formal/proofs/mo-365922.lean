import OMAStatements.S_mo_365922

open Set MeasureTheory

namespace OMA.S_mo_365922

private theorem linear_deriv (q x : ℝ) : HasDerivAt (fun y : ℝ => q*y) q x := by
  simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul q

private theorem cos_deriv (q x : ℝ) :
    HasDerivAt (fun x => Real.cos (q*x)) (-Real.sin (q*x)*q) x := by
  exact (Real.hasDerivAt_cos (q*x)).comp x (linear_deriv q x)

private theorem sin_deriv (q x : ℝ) :
    HasDerivAt (fun x => Real.sin (q*x)) (Real.cos (q*x)*q) x := by
  exact (Real.hasDerivAt_sin (q*x)).comp x (linear_deriv q x)

private theorem cosh_deriv (q x : ℝ) :
    HasDerivAt (fun x => Real.cosh (q*x)) (Real.sinh (q*x)*q) x := by
  exact (Real.hasDerivAt_cosh (q*x)).comp x (linear_deriv q x)

private theorem sinh_deriv (q x : ℝ) :
    HasDerivAt (fun x => Real.sinh (q*x)) (Real.cosh (q*x)*q) x := by
  exact (Real.hasDerivAt_sinh (q*x)).comp x (linear_deriv q x)

theorem wall_dx (q h x y : ℝ) :
    deriv (fun X => wallMode q h X y) x =
      (-Real.sin (q*x)*q)*Real.cosh (q*y)/Real.cosh (q*h) := by
  unfold wallMode
  exact (((cos_deriv q x).mul_const _).div_const _).deriv

theorem wall_dy (q h x y : ℝ) :
    deriv (wallMode q h x) y =
      Real.cos (q*x)*(Real.sinh (q*y)*q)/Real.cosh (q*h) := by
  unfold wallMode
  exact (((cosh_deriv q y).const_mul _).div_const _).deriv

theorem wall_harmonic (q h x y : ℝ) :
    deriv (fun X => deriv (fun X' => wallMode q h X' y) X) x +
      deriv (fun Y => deriv (wallMode q h x) Y) y = 0 := by
  simp only [wall_dx, wall_dy]
  rw [show deriv (fun X => (-Real.sin (q*X)*q)*Real.cosh (q*y)/Real.cosh (q*h)) x =
      (-(Real.cos (q*x)*q)*q)*Real.cosh (q*y)/Real.cosh (q*h) from
    (((((sin_deriv q x).neg).mul_const q).mul_const _).div_const _).deriv]
  rw [show deriv (fun Y => Real.cos (q*x)*(Real.sinh (q*Y)*q)/Real.cosh (q*h)) y =
      Real.cos (q*x)*((Real.cosh (q*y)*q)*q)/Real.cosh (q*h) from
    ((((sinh_deriv q y).mul_const q).const_mul _).div_const _).deriv]
  ring

theorem flux_primitive (q h : ℝ) :
    fluxPrimitive q h 0 = 0 ∧ ∀ x,
      HasDerivAt (fluxPrimitive q h) (normalMultiplier q h * Real.cos (q*x)) x := by
  refine ⟨by simp [fluxPrimitive],?_⟩
  intro x
  have hconst := (sin_deriv q x).const_mul (Real.sinh (q*h) / Real.cosh (q*h))
  have he : Real.sinh (q*h)/Real.cosh (q*h)*(Real.cos (q*x)*q) =
      normalMultiplier q h * Real.cos (q*x) := by unfold normalMultiplier; ring
  rw [← he]
  exact hconst

theorem coolant_mode (α q : ℝ) (hα : 0 < α) :
    coolantMode α q 0 = 0 ∧
    ∀ x, HasDerivAt (coolantMode α q) (α*(Real.cos (q*x)-coolantMode α q x)) x := by
  refine ⟨by simp [coolantMode],?_⟩
  intro x
  have he := (Real.hasDerivAt_exp (-α*x)).comp x (linear_deriv (-α) x)
  have hv := (((cos_deriv q x).sub he).const_mul α).add ((sin_deriv q x).const_mul q)
  have hd : 0 < α^2+q^2 := by positivity
  have hcalc : α/(α^2+q^2)*(α*((-Real.sin (q*x)*q)-Real.exp (-α*x)*(-α)) +
      q*(Real.cos (q*x)*q)) = α*(Real.cos (q*x)-coolantMode α q x) := by
    unfold coolantMode
    field_simp [hd.ne']
    ring
  rw [← hcalc]
  exact hv.const_mul _

theorem outlet_energy (α L g h : ℝ) (t U F : ℝ → ℝ) (hL : 0 ≤ L) (hh : h ≠ 0)
    (hder : ∀ x ∈ Icc 0 L, HasDerivAt t (α*(U x-t x)) x)
    (hI : IntervalIntegrable (fun x => U x-t x) volume 0 L)
    (hflux : ∀ x ∈ Icc 0 L, F x = h*(U x-t x))
    (hbalance : (∫ x in (0 : ℝ)..L, F x) = g*L) :
    t L-t 0 = α*g*L/h := by
  have hg : (∫ x in (0 : ℝ)..L, F x) = h*(∫ x in (0 : ℝ)..L, U x-t x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (by simpa only [EqOn,uIcc_of_le hL] using hflux)
  have hfund : (∫ x in (0 : ℝ)..L, α*(U x-t x)) = t L-t 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa only [uIcc_of_le hL] using hder
    · exact hI.const_mul _
  rw [hg] at hbalance
  rw [intervalIntegral.integral_const_mul] at hfund
  rw [← hfund, eq_div_iff hh]
  linarith only [congrArg (fun v : ℝ => α*v) hbalance]

theorem shifted_residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (d η : ℝ) (hgap : η < d)
    (hA : ∀ x, d*‖x‖ ≤ ‖A x‖) (hB : ∀ x, ‖B x‖ ≤ η*‖x‖)
    (u v f : E) (hu : A u+B u = f) :
    ‖u-v‖ ≤ ‖A v+B v-f‖/(d-η) := by
  have hd := sub_pos.mpr hgap
  apply (le_div_iff₀ hd).mpr
  have ht := norm_sub_le (A (u-v)+B (u-v)) (B (u-v))
  rw [add_sub_cancel_right] at ht
  have he : A (u-v)+B (u-v) = -(A v+B v-f) := by
    rw [map_sub,map_sub, ← hu]
    abel
  rw [he,norm_neg] at ht
  nlinarith only [hA (u-v),hB (u-v),ht]

end OMA.S_mo_365922

open OMA.S_mo_365922

theorem OMA.solution : type_of% @OMA.S_mo_365922.main := by
  refine ⟨wall_harmonic,?_,flux_primitive,coolant_mode,outlet_energy,shifted_residual⟩
  intro L h m hL
  let q := (m : ℝ)*Real.pi/L
  have hq : q*L = (m : ℝ)*Real.pi := div_mul_cancel₀ _ hL.ne'
  have hcosh := (Real.cosh_pos (q*h)).ne'
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact mul_div_cancel_right₀ _ hcosh
  · intro x
    rw [wall_dy]
    simp
  · intro y
    rw [wall_dx,wall_dx,hq]
    simp
  · intro x
    rw [wall_dy,normalMultiplier]
    ring

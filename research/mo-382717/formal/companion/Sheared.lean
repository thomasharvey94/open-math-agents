import DuffingProof

open OMA.S_mo_382717 Set

namespace DuffingSheared

def energy (c γ : ℝ) (e w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (c*e t)^2+(w t+γ*e t)^2

def energyDerivative (c γ a residual : ℝ) (e w : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2*γ*energy c γ e w t + 2*(c^2-a+γ^2)*e t*(w t+γ*e t) - 2*(w t+γ*e t)*residual

theorem energy_identity (c γ a residual : ℝ) (e w : ℝ → ℝ) (t : ℝ)
    (he : HasDerivAt e (w t) t)
    (hw : HasDerivAt w (-2*γ*w t-a*e t-residual) t) :
    HasDerivAt (energy c γ e w) (energyDerivative c γ a residual e w t) t := by
  have h := ((he.const_mul c).pow 2).add ((hw.add (he.const_mul γ)).pow 2)
  convert! h using 1
  norm_num [energyDerivative, energy]
  ring

theorem pointwise (c γ b ρ a residual : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hs : |c^2-a+γ^2| ≤ b) (hr : |residual| ≤ ρ) (e w : ℝ → ℝ) (t : ℝ) :
    energyDerivative c γ a residual e w t ≤
      2*(-γ+b/(2*c))*energy c γ e w t+2*ρ*Real.sqrt (energy c γ e w t) := by
  let z := c*e t
  let y := w t+γ*e t
  have hq : 2 * |z*y| ≤ z^2+y^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|z| - |y|), sq_abs z, sq_abs y]
  have hz : |y| ≤ Real.sqrt (energy c γ e w t) := by
    have h0 : 0 ≤ energy c γ e w t := by unfold energy; positivity
    have hh : y^2 ≤ energy c γ e w t := le_add_of_nonneg_left (sq_nonneg z)
    rw [← Real.sq_sqrt h0] at hh
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hh
  have hcross : 2*(c^2-a+γ^2)*e t*y ≤ (b/c)*(z^2+y^2) := calc
    _ ≤ |2*(c^2-a+γ^2)*e t*y| := le_abs_self _
    _ = 2 * |c^2-a+γ^2| * |e t*y| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ ≤ 2*b * |e t*y| := by gcongr
    _ = (b/c)*(2 * |z*y|) := by
      simp only [abs_mul, z, abs_of_pos hc]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (div_nonneg hb hc.le)
  have hres : -2*y*residual ≤ 2*ρ*Real.sqrt (energy c γ e w t) := calc
    _ ≤ |-2*y*residual| := le_abs_self _
    _ = 2 * |residual| * |y| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hz (abs_nonneg _) (by positivity)
  change -2*γ*(z^2+y^2)+2*(c^2-a+γ^2)*e t*y-2*y*residual ≤
    2*(-γ+b/(2*c))*(z^2+y^2)+2*ρ*Real.sqrt (energy c γ e w t)
  have hh : b/(2*c) = (b/c)/2 := by field_simp
  rw [hh]
  linarith only [hcross,hres]

theorem propagate (c γ b ρ T : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (a residual e w : ℝ → ℝ)
    (hE : ∀ t ∈ Icc 0 T, HasDerivAt e (w t) t ∧ HasDerivAt w
      (-2*γ*w t-a t*e t-residual t) t)
    (hSlope : ∀ t ∈ Icc 0 T, |c^2-a t+γ^2| ≤ b)
    (hResidual : ∀ t ∈ Icc 0 T, |residual t| ≤ ρ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Real.sqrt (energy c γ e w t) ≤ errorEnvelope (-γ+b/(2*c)) ρ
      (Real.sqrt (energy c γ e w 0)) t := by
  apply mo382717_energy_growth T hT (-γ+b/(2*c)) ρ hρ (energy c γ e w)
      (fun s => energyDerivative c γ (a s) (residual s) e w s) _ _ _ t ht
  · intro s _
    unfold energy
    positivity
  · intro s hs
    exact energy_identity c γ (a s) (residual s) e w s (hE s hs).1 (hE s hs).2
  · intro s hs
    exact pointwise c γ b ρ (a s) (residual s) hc hb hρ (hSlope s hs) (hResidual s hs) e w s

theorem displacement_bound (c γ : ℝ) (hc : 0 < c) (e w : ℝ → ℝ) (t : ℝ) :
    |e t| ≤ Real.sqrt (energy c γ e w t)/c := by
  have h0 : 0 ≤ energy c γ e w t := by unfold energy; positivity
  have hs : (c*e t)^2 ≤ energy c γ e w t := le_add_of_nonneg_right (sq_nonneg _)
  rw [← Real.sq_sqrt h0] at hs
  have hh : c * |e t| ≤ Real.sqrt (energy c γ e w t) := by
    simpa only [abs_mul, abs_of_pos hc, abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hs
  exact (le_div_iff₀ hc).mpr ((mul_comm (|e t|) c).le.trans hh)

private theorem envelope_derivative (l ρ initial t : ℝ) :
    HasDerivAt (errorEnvelope l ρ initial) (Real.exp (l*t)*(l*initial+ρ)) t := by
  by_cases hl : l = 0
  · subst l
    have h := ((hasDerivAt_id t).const_mul ρ).const_add initial
    have hfun : errorEnvelope 0 ρ initial = fun s => initial+ρ*s := by
      ext s
      simp [errorEnvelope,growth]
    rw [hfun]
    convert! h using 1
    norm_num
  · have he : HasDerivAt (fun s => Real.exp (l*s)) (Real.exp (l*t)*l) t := by
      simpa using ((hasDerivAt_id t).const_mul l).exp
    have h := (he.mul_const initial).add (((he.sub_const 1).div_const l).const_mul ρ)
    have hfun : errorEnvelope l ρ initial =
        fun s => Real.exp (l*s)*initial + ρ*((Real.exp (l*s)-1)/l) := by
      ext s
      simp [errorEnvelope,growth,hl]
    rw [hfun]
    convert! h using 1
    field_simp

theorem piece_peak (l ρ initial horizon t : ℝ) (ht : t ∈ Icc 0 horizon) :
    errorEnvelope l ρ initial t ≤
      max initial (errorEnvelope l ρ initial horizon) := by
  by_cases h : 0 ≤ l*initial+ρ
  · have hm : Monotone (errorEnvelope l ρ initial) := monotone_of_deriv_nonneg
      (fun s => (envelope_derivative l ρ initial s).differentiableAt)
      (fun s => by
        rw [(envelope_derivative l ρ initial s).deriv]
        exact mul_nonneg (Real.exp_nonneg _) h)
    exact (hm ht.2).trans (le_max_right _ _)
  · have hm : Antitone (errorEnvelope l ρ initial) := antitone_of_deriv_nonpos
      (fun s => (envelope_derivative l ρ initial s).differentiableAt)
      (fun s => by
        rw [(envelope_derivative l ρ initial s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (le_of_not_ge h))
    have h0 : errorEnvelope l ρ initial 0 = initial := by
      by_cases hl : l = 0 <;> simp [errorEnvelope,growth,hl]
    exact (hm ht.1).trans (h0.le.trans (le_max_left _ _))

end DuffingSheared

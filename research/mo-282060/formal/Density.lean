import FluidMoment

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_282060

private theorem set_lintegral_add (f : ℝ → ℝ≥0∞) (hf : Measurable f) (c : ℝ) :
    (∫⁻ s in Ioi (0 : ℝ), f (c+s)) = ∫⁻ w in Ioi c, f w := by
  have hm : Measurable (fun s : ℝ => c+s) := by fun_prop
  have hpre : (fun s : ℝ => c+s) ⁻¹' Ioi c = Ioi (0 : ℝ) := by
    ext s
    change (c < c+s) ↔ (0 < s)
    constructor <;> intro h <;> linarith
  rw [← lintegral_map hf hm, ← hpre, ← Measure.restrict_map hm measurableSet_Ioi,
    (measurePreserving_add_left (volume : Measure ℝ) c).map_eq]

/-- Unnormalized density of (w=s+(1-α)y) under the Gamma and exponential weights. -/
noncomputable def pushDensity (m : ℕ) (α w : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), if (1-α)*y < w then
    gammaKernel m y * gammaKernel 0 (w-(1-α)*y) else 0

theorem pushDensity_measurable (m : ℕ) (α : ℝ) : Measurable (pushDensity m α) := by
  unfold pushDensity
  apply Measurable.lintegral_prod_right
  change Measurable (fun z : ℝ × ℝ =>
    if (1-α)*z.2 < z.1 then gammaKernel m z.2 * gammaKernel 0 (z.1-(1-α)*z.2) else 0)
  apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_fst) _ measurable_const
  exact ((measurable_gammaKernel m).comp measurable_snd).mul
    ((measurable_gammaKernel 0).comp
      (show Measurable (fun z : ℝ × ℝ => z.1-(1-α)*z.2) by fun_prop))

/-- A single integral against the density evaluates every measurable
nonnegative test of the pushed-forward Gamma and exponential variables. -/
theorem pushDensity_integral (m : ℕ) (α : ℝ) (K : ℝ → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      gammaKernel m y * gammaKernel 0 s * K (s+(1-α)*y)) =
      ∫⁻ w, pushDensity m α w * K w := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun y w =>
    if (1-α)*y < w then gammaKernel m y * gammaKernel 0 (w-(1-α)*y) else 0
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ =>
      if (1-α)*z.1 < z.2 then gammaKernel m z.1 * gammaKernel 0 (z.2-(1-α)*z.1) else 0)
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) _ measurable_const
    exact ((measurable_gammaKernel m).comp measurable_fst).mul
      ((measurable_gammaKernel 0).comp
        (show Measurable (fun z : ℝ × ℝ => z.2-(1-α)*z.1) by fun_prop))
  calc
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ w in Ioi ((1-α)*y),
          gammaKernel m y * gammaKernel 0 (w-(1-α)*y) * K w := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      let g : ℝ → ℝ≥0∞ := fun w =>
        gammaKernel m y * gammaKernel 0 (w-(1-α)*y) * K w
      have hg : Measurable g := by
        unfold g
        exact (measurable_const.mul ((measurable_gammaKernel 0).comp
          (show Measurable (fun w : ℝ => w-(1-α)*y) by fun_prop))).mul hK
      simpa [g, add_comm ((1-α)*y)] using set_lintegral_add g hg ((1-α)*y)
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ w, f y w * K w := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun w => ?_)
      by_cases h : (1-α)*y < w <;> simp [f, Set.indicator, h]
    _ = ∫⁻ w, ∫⁻ y in Ioi (0 : ℝ), f y w * K w :=
      lintegral_lintegral_swap (hf.mul (hK.comp measurable_snd)).aemeasurable
    _ = _ := by
      refine lintegral_congr fun w => ?_
      have hh : Measurable (f · w) :=
        hf.comp (show Measurable (fun y : ℝ => (y,w)) by fun_prop)
      rw [lintegral_mul_const _ hh]
      rfl

theorem fluidMoment_density (m ℓ : ℕ) (negative : Bool) {α ε : ℝ} (hα : 0 < α) :
    fluidMoment m ℓ negative α ε =
      ENNReal.ofReal (α^(m+1)) *
        (∫⁻ w, pushDensity m α w * branchPower negative ℓ (1+w/ε)) /
          ((m+1).factorial : ℝ≥0∞) := by
  rw [fluidMoment_reduction m ℓ negative hα]
  have hK : Measurable (fun w : ℝ => branchPower negative ℓ (1+w/ε)) :=
    (measurable_branchPower negative ℓ).comp
      (show Measurable (fun w : ℝ => 1+w/ε) by fun_prop)
  rw [← pushDensity_integral m α _ hK]

private theorem set_lintegral_scale_pos (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal a * f (a*y)) =
      ∫⁻ x in Ioi (0 : ℝ), f x := by
  have hm : Measurable (fun y : ℝ => a*y) := by fun_prop
  have hpre : (fun y : ℝ => a*y) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    exact ⟨fun h => pos_of_mul_pos_right h ha.le, fun h => mul_pos ha h⟩
  have hfa : Measurable (fun y => f (a*y)) := hf.comp hm
  rw [lintegral_const_mul _ hfa, ← lintegral_map hf hm, ← hpre,
    ← Measure.restrict_map hm measurableSet_Ioi, Real.map_volume_mul_left ha.ne',
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr ha), ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
    mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul, hpre]

private theorem density_scaling_identity (m : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 ≤ y)
    (w : ℝ) :
    ENNReal.ofReal (α^(m+1)) * (gammaKernel m y * gammaKernel 0 (w-(1-α)*y)) =
      ENNReal.ofReal (Real.exp (-w)) * (ENNReal.ofReal α * gammaKernel m (α*y)) := by
  unfold gammaKernel
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-y)*y^m),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ α^(m+1)),
    ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [pow_zero, mul_one, pow_succ, mul_pow]
  have he : Real.exp (-y) * Real.exp (-(w-(1-α)*y)) =
      Real.exp (-w) * Real.exp (-(α*y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination (α^m * α * y^m) * he

/-- Scaling the density by (α^{m+1}) leaves an exponential times a truncated
unnormalized Gamma mass. The inequality selects the lower or upper tail. -/
theorem pushDensity_scaled (m : ℕ) {α : ℝ} (hα : 0 < α) (w : ℝ) :
    ENNReal.ofReal (α^(m+1)) * pushDensity m α w =
      ENNReal.ofReal (Real.exp (-w)) *
        ∫⁻ x in Ioi (0 : ℝ),
          if (1-α)*x < α*w then gammaKernel m x else 0 := by
  let f : ℝ → ℝ≥0∞ := fun y =>
    if (1-α)*y < w then gammaKernel m y * gammaKernel 0 (w-(1-α)*y) else 0
  have hf : Measurable f := by
    unfold f
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      ((measurable_gammaKernel m).mul ((measurable_gammaKernel 0).comp
        (show Measurable (fun y : ℝ => w-(1-α)*y) by fun_prop))) measurable_const
  let g : ℝ → ℝ≥0∞ := fun x => if (1-α)*x < α*w then gammaKernel m x else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      (measurable_gammaKernel m) measurable_const
  change ENNReal.ofReal (α^(m+1)) * (∫⁻ y in Ioi (0 : ℝ), f y) =
    ENNReal.ofReal (Real.exp (-w)) * (∫⁻ x in Ioi (0 : ℝ), g x)
  rw [← set_lintegral_scale_pos g hg hα, ← lintegral_const_mul _ hf]
  have hga : Measurable (fun y : ℝ => ENNReal.ofReal α * g (α*y)) :=
    measurable_const.mul (hg.comp (show Measurable (fun y : ℝ => α*y) by fun_prop))
  rw [← lintegral_const_mul _ hga]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hcond : (1-α)*(α*y) < α*w ↔ (1-α)*y < w := by
    rw [show (1-α)*(α*y) = α*((1-α)*y) by ring]
    exact mul_lt_mul_iff_of_pos_left hα
  unfold f g
  rw [if_congr hcond rfl rfl]
  by_cases hw : (1-α)*y < w
  · simp only [if_pos hw]
    exact density_scaling_identity m hα (show 0 < y from hy).le w
  · simp [hw]

theorem pushDensity_scaled_low (m : ℕ) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (w : ℝ) :
    ENNReal.ofReal (α^(m+1)) * pushDensity m α w =
      ENNReal.ofReal (Real.exp (-w)) *
        ∫⁻ x in Ioo (0 : ℝ) (α*w/(1-α)), gammaKernel m x := by
  rw [pushDensity_scaled m hα]
  congr 1
  rw [show Ioo (0 : ℝ) (α*w/(1-α)) = Iio (α*w/(1-α)) ∩ Ioi 0 by
    ext x; exact and_comm]
  rw [← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have h : (1-α)*x < α*w ↔ x < α*w/(1-α) := by
    rw [lt_div_iff₀ (sub_pos.mpr hα₁), mul_comm x]
  simp [h, Set.indicator]

theorem pushDensity_scaled_high (m : ℕ) {α : ℝ} (hα : 1 < α) (w : ℝ) :
    ENNReal.ofReal (α^(m+1)) * pushDensity m α w =
      ENNReal.ofReal (Real.exp (-w)) *
        ∫⁻ x in Ioi (max 0 (α*(-w)/(α-1))), gammaKernel m x := by
  rw [pushDensity_scaled m (by linarith : 0 < α)]
  congr 1
  rw [show Ioi (max 0 (α*(-w)/(α-1))) = Ioi (α*(-w)/(α-1)) ∩ Ioi 0 by
    ext x; simp [and_comm]]
  have hs : MeasurableSet (Ioi (α*(-w)/(α-1))) := measurableSet_Ioi
  rw [← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have h : (1-α)*x < α*w ↔ α*(-w)/(α-1) < x := by
    rw [div_lt_iff₀ (sub_pos.mpr hα)]
    constructor <;> intro hh <;> nlinarith
  simp [h, Set.indicator]

#print axioms pushDensity_integral
#print axioms fluidMoment_density
#print axioms pushDensity_scaled_low
#print axioms pushDensity_scaled_high

end OMA.S_mo_282060

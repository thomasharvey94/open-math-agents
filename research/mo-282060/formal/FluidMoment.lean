import Mathlib

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_282060

private theorem set_lintegral_scale (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal a * f (a * v)) =
      ∫⁻ y in Ioo (0 : ℝ) a, f y := by
  have hm : Measurable (fun v : ℝ => a * v) := by fun_prop
  have hpre : (fun v : ℝ => a * v) ⁻¹' Ioo (0 : ℝ) a = Ioo (0 : ℝ) 1 := by
    ext v
    change (0 < a * v ∧ a * v < a) ↔ (0 < v ∧ v < 1)
    constructor
    · rintro ⟨hv, h1⟩
      refine ⟨pos_of_mul_pos_right hv ha.le, ?_⟩
      by_contra! hv'
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hv')]
    · rintro ⟨hv, h1⟩
      exact ⟨mul_pos ha hv, by nlinarith [mul_pos ha (sub_pos.mpr h1)]⟩
  have hfa : Measurable (fun v => f (a*v)) := hf.comp hm
  rw [lintegral_const_mul _ hfa, ← lintegral_map hf hm, ← hpre,
    ← Measure.restrict_map hm measurableSet_Ioo, Real.map_volume_mul_left ha.ne',
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr ha), ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
    mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

private theorem set_lintegral_translate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ) :
    (∫⁻ x in Ioi y, f (x - y)) = ∫⁻ s in Ioi (0 : ℝ), f s := by
  have hm : Measurable (fun x : ℝ => -y + x) := by fun_prop
  have hpre : (fun x : ℝ => -y + x) ⁻¹' Ioi (0 : ℝ) = Ioi y := by
    ext x
    change (0 < -y + x) ↔ (y < x)
    constructor <;> intro h <;> linarith
  simp_rw [sub_eq_neg_add]
  rw [← lintegral_map hf hm, ← hpre, ← Measure.restrict_map hm measurableSet_Ioi,
    (measurePreserving_add_left (volume : Measure ℝ) (-y)).map_eq]

/-- The change of variables `(x,v) ↦ (v*x,x-v*x)` on the positive quadrant. -/
theorem quadrant_substitution (H : ℝ → ℝ → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    (∫⁻ x in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1,
      ENNReal.ofReal x * H (x*v) (x-x*v)) =
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), H y s := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    if 0 < y ∧ y < x then H y (x-y) else 0
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ =>
      if 0 < z.2 ∧ z.2 < z.1 then H z.2 (z.1-z.2) else 0)
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
      (hH.comp (show Measurable (fun z : ℝ × ℝ => (z.2,z.1-z.2)) by fun_prop)) measurable_const
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) x, H y (x-y) := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro x hx
      exact set_lintegral_scale (fun y => H y (x-y))
        (hH.comp (show Measurable (fun y : ℝ => (y,x-y)) by fun_prop)) hx
    _ = ∫⁻ x, ∫⁻ y, f x y := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr ?_
      intro x
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
          ← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr (fun y => by simp [f, Set.indicator, Set.mem_Ioo])
      · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
        have hz (y : ℝ) : f x y = 0 := if_neg (fun h => hx (h.1.trans h.2))
        simp [hz]
    _ = ∫⁻ y, ∫⁻ x, f x y := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioi y, H y (x-y) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr ?_
      intro y
      by_cases hy : 0 < y
      · rw [Set.indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy),
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr ?_
        intro x
        simp [f, hy, Set.indicator, Set.mem_Ioi]
      · rw [Set.indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
        simp [f, hy]
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro y _
      exact set_lintegral_translate (H y)
        (hH.comp (show Measurable (fun s : ℝ => (y,s)) by fun_prop)) y

noncomputable def gammaKernel (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x) * x^m)

theorem measurable_gammaKernel (m : ℕ) : Measurable (gammaKernel m) := by
  unfold gammaKernel
  fun_prop

private theorem gammaKernel_split (m : ℕ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) :
    ENNReal.ofReal (v^m) * gammaKernel (m+1) x =
    ENNReal.ofReal x * (gammaKernel m (x*v) * gammaKernel 0 (x-x*v)) := by
  unfold gammaKernel
  rw [← ENNReal.ofReal_mul (pow_nonneg hv _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (mul_nonneg hx hv) _)),
    ← ENNReal.ofReal_mul hx]
  congr 1
  rw [pow_succ, mul_pow, pow_zero, mul_one]
  have h : Real.exp (-(x*v)) * Real.exp (-(x-x*v)) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination -(x * x ^ m * v ^ m) * h

/-- The positive-quadrant reduction with any measurable test kernel, applicable
to both components of a lateral value on the real branch cut. -/
theorem weighted_moment_substitution (m : ℕ) (α ε : ℝ) (K : ℝ → ℝ≥0∞)
    (hK : Measurable K) :
    (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (v^m) * gammaKernel (m+1) x * K (1-((α*v-1)/ε)*x)) =
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      gammaKernel m y * gammaKernel 0 s * K (1+(s+(1-α)*y)/ε) := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun v x =>
    ENNReal.ofReal (v^m) * gammaKernel (m+1) x * K (1-((α*v-1)/ε)*x)
  let H : ℝ → ℝ → ℝ≥0∞ := fun y s =>
    gammaKernel m y * gammaKernel 0 s * K (1+(s+(1-α)*y)/ε)
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (z.1^m) * gammaKernel (m+1) z.2 * K (1-((α*z.1-1)/ε)*z.2))
    unfold gammaKernel
    fun_prop
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun z : ℝ × ℝ =>
      gammaKernel m z.1 * gammaKernel 0 z.2 * K (1+(z.2+(1-α)*z.1)/ε))
    unfold gammaKernel
    fun_prop
  change (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ), f v x) = _
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine (show (∫⁻ x in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1, f v x) =
      (∫⁻ x in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1,
        ENNReal.ofReal x * H (x*v) (x-x*v)) from ?_).trans (quadrant_substitution H hH)
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx =>
    setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hx' : 0 < x := hx
  have hv' : 0 < v ∧ v < 1 := hv
  have hid : 1-((α*v-1)/ε)*x = 1+((x-x*v)+(1-α)*(x*v))/ε := by
    simp only [div_eq_mul_inv]
    ring
  dsimp only [f, H]
  rw [hid, gammaKernel_split m hx'.le hv'.1.le]
  ac_rfl

/-- The power on the positive side, or the magnitude of the imaginary
component on the negative side, for the exponent `ℓ+1/2`. -/
noncomputable def branchPower (negative : Bool) (ℓ : ℕ) (u : ℝ) : ℝ≥0∞ :=
  let w := max 0 (if negative then -u else u)
  ENNReal.ofReal (w^ℓ * Real.sqrt w)

theorem measurable_branchPower (negative : Bool) (ℓ : ℕ) :
    Measurable (branchPower negative ℓ) := by
  cases negative <;> unfold branchPower <;> dsimp <;> fun_prop

/-- The integer-shape Gamma integral for one nonnegative component of ₂F₀. -/
noncomputable def twoFzeroComponent (m ℓ : ℕ) (negative : Bool) (z : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ioi (0 : ℝ),
    gammaKernel (m+1) x * branchPower negative ℓ (1-z*x)) /
      ((m+1).factorial : ℝ≥0∞)

/-- The source moment with the normalizer pulled outside the integral. -/
noncomputable def fluidMoment (m ℓ : ℕ) (negative : Bool) (α ε : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
    ∫⁻ x in Ioi (0 : ℝ),
      gammaKernel (m+1) x * branchPower negative ℓ (1-((t-1)/ε)*x)) /
    ((m+1).factorial : ℝ≥0∞)

theorem scaled_moment_substitution (m : ℕ) {α : ℝ} (hα : 0 < α) (ε : ℝ)
    (K : ℝ → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
      ∫⁻ x in Ioi (0 : ℝ), gammaKernel (m+1) x * K (1-((t-1)/ε)*x)) =
    ENNReal.ofReal (α^(m+1)) *
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        gammaKernel m y * gammaKernel 0 s * K (1+(s+(1-α)*y)/ε) := by
  let G : ℝ → ℝ → ℝ≥0∞ := fun t x =>
    gammaKernel (m+1) x * K (1-((t-1)/ε)*x)
  let g : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ioi (0 : ℝ), G t x
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (fun z : ℝ × ℝ =>
      gammaKernel (m+1) z.2 * K (1-((z.1-1)/ε)*z.2))
    unfold gammaKernel
    fun_prop
  have hg : Measurable g := hG.lintegral_prod_right
  have hg' : Measurable (fun t : ℝ => ENNReal.ofReal (t^m) * g t) := by fun_prop
  have hv :
      Measurable (fun v : ℝ =>
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v^m) * G (α*v) x) := by
    apply Measurable.lintegral_prod_right
    change Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1^m) * G (α*z.1) z.2)
    refine (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1^m)) by fun_prop).mul ?_
    exact hG.comp (show Measurable (fun z : ℝ × ℝ => (α*z.1,z.2)) by fun_prop)
  calc
    _ = ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal α * (ENNReal.ofReal ((α*v)^m) * g (α*v)) :=
      (set_lintegral_scale _ hg' hα).symm
    _ = ENNReal.ofReal (α^(m+1)) *
          ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (v^m) * G (α*v) x := by
      rw [← lintegral_const_mul _ hv]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv' => ?_
      have hv₀ : 0 ≤ v := (show 0 < v ∧ v < 1 from hv').1.le
      have hGv : Measurable (G (α*v)) :=
        hG.comp (show Measurable (fun x : ℝ => (α*v,x)) by fun_prop)
      rw [lintegral_const_mul _ hGv, mul_pow, ENNReal.ofReal_mul (pow_nonneg hα.le _),
        pow_succ', ENNReal.ofReal_mul hα.le]
      simp only [g, mul_assoc]
    _ = _ := by
      congr 1
      simp_rw [G, ← mul_assoc]
      exact weighted_moment_substitution m α ε K hK

theorem fluidMoment_reduction (m ℓ : ℕ) (negative : Bool) {α ε : ℝ} (hα : 0 < α) :
    fluidMoment m ℓ negative α ε =
      ENNReal.ofReal (α^(m+1)) *
        (∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          gammaKernel m y * gammaKernel 0 s *
          branchPower negative ℓ (1+(s+(1-α)*y)/ε)) /
        ((m+1).factorial : ℝ≥0∞) := by
  unfold fluidMoment
  rw [scaled_moment_substitution m hα ε _ (measurable_branchPower negative ℓ)]

theorem gammaKernel_mass (m : ℕ) :
    (∫⁻ x in Ioi (0 : ℝ), gammaKernel m x) = (m.factorial : ℝ≥0∞) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^m) (Ioi (0 : ℝ)) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using Real.GammaIntegral_convergent hm
  unfold gammaKernel
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have h := (Real.Gamma_eq_integral hm).symm.trans (Real.Gamma_nat_eq_factorial m)
    simp only [add_sub_cancel_right, Real.rpow_natCast] at h
    rw [h, ENNReal.ofReal_natCast]
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (show 0 < x from hx).le _)

/-- For `α=1`, the normalized kernel no longer depends on the moment index. -/
theorem fluidMoment_unit (m ℓ : ℕ) (negative : Bool) (ε : ℝ) :
    fluidMoment m ℓ negative 1 ε =
      (∫⁻ s in Ioi (0 : ℝ), gammaKernel 0 s * branchPower negative ℓ (1+s/ε)) /
        ((m : ℝ≥0∞)+1) := by
  rw [fluidMoment_reduction m ℓ negative (by positivity : (0 : ℝ) < 1)]
  simp only [one_pow, ENNReal.ofReal_one, one_mul, sub_self, zero_mul, add_zero]
  have hK : Measurable (fun s : ℝ => gammaKernel 0 s * branchPower negative ℓ (1+s/ε)) :=
    (measurable_gammaKernel 0).mul ((measurable_branchPower negative ℓ).comp
      (show Measurable (fun s : ℝ => 1+s/ε) by fun_prop))
  simp_rw [mul_assoc, lintegral_const_mul _ hK]
  rw [lintegral_mul_const _ (measurable_gammaKernel m), gammaKernel_mass, Nat.factorial_succ]
  push_cast
  have h0 : (m.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have ht : (m.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [mul_comm ((m : ℝ≥0∞)+1), ENNReal.mul_div_mul_left _ _ h0 ht]

private theorem expKernel_mass {a : ℝ} (ha : 0 < a) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((-a)*s))) = ENNReal.ofReal a⁻¹ := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) (0 : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp [div_eq_mul_inv]
  · exact ae_of_all _ (fun s => Real.exp_nonneg _)

/-- A geometric-exponential bound for the unnormalized integer-shape Gamma tail. -/
theorem gammaKernel_tail (q : ℕ) {R : ℝ} (hR : 0 < R) (hq : (q : ℝ) < R) :
    (∫⁻ x in Ioi R, gammaKernel q x) ≤
      ENNReal.ofReal (Real.exp (-R) * R^q / (1-(q:ℝ)/R)) := by
  let a : ℝ := 1-(q:ℝ)/R
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hR).mpr hq)
  let C : ℝ := Real.exp (-R) * R^q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htrans : (∫⁻ x in Ioi R, gammaKernel q x) =
      ∫⁻ s in Ioi (0 : ℝ), gammaKernel q (s+R) := by
    have h := set_lintegral_translate (fun s => gammaKernel q (s+R))
      ((measurable_gammaKernel q).comp (show Measurable (fun s : ℝ => s+R) by fun_prop)) R
    simpa using h
  rw [htrans]
  calc
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal C *
          ENNReal.ofReal (Real.exp ((-a)*s)) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
      have hsp : 0 < s := hs
      have hp : (1+s/R)^q ≤ Real.exp ((q:ℝ)*(s/R)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (s/R)) _
      have hmul : (s+R)^q ≤ R^q * Real.exp ((q:ℝ)*(s/R)) := by
        have hid : s+R=R*(1+s/R) := by field_simp [hR.ne']; ring
        rw [hid, mul_pow]
        exact mul_le_mul_of_nonneg_left hp (by positivity)
      rw [← ENNReal.ofReal_mul hC]
      unfold gammaKernel
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp (-(s+R)) * (R^q * Real.exp ((q:ℝ)*(s/R))) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
        _ = C * Real.exp ((-a)*s) := by
          have he : -(s+R)+(q:ℝ)*(s/R) = -R+(-a)*s := by
            dsimp [a]
            simp only [div_eq_mul_inv]
            ring
          calc
            _ = R^q * Real.exp (-(s+R)+(q:ℝ)*(s/R)) := by rw [Real.exp_add]; ring
            _ = _ := by rw [he, Real.exp_add]; dsimp [C]; ring
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), expKernel_mass ha, ← ENNReal.ofReal_mul hC]
      rfl

private theorem component_kernel_tail_bound (m ℓ : ℕ) (negative : Bool) (z : ℝ)
    {x : ℝ} (hx : 1 ≤ x) :
    gammaKernel (m+1) x * branchPower negative ℓ (1-z*x) ≤
      ENNReal.ofReal ((1+|z|)^(ℓ+1)) * gammaKernel (m+ℓ+2) x := by
  let w : ℝ := max 0 (if negative then -(1-z*x) else 1-z*x)
  let B : ℝ := (1+|z|)*x
  have hx0 : 0 ≤ x := by linarith
  have hB : 1 ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (abs_nonneg z) hx0]
  have hw0 : 0 ≤ w := le_max_left _ _
  have hwB : w ≤ B := by
    refine max_le (by linarith) ?_
    have hneg := mul_le_mul_of_nonneg_right (neg_abs_le z) hx0
    have hpos := mul_le_mul_of_nonneg_right (le_abs_self z) hx0
    cases negative <;> dsimp [B] at * <;> nlinarith
  have hsqrt : Real.sqrt w ≤ B := by
    rw [Real.sqrt_le_left (by linarith : 0 ≤ B)]
    exact hwB.trans (by nlinarith [mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.mpr hB)])
  have hpow : w^ℓ * Real.sqrt w ≤ B^(ℓ+1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hw0 hwB _) hsqrt (Real.sqrt_nonneg _) (by positivity)
  unfold gammaKernel branchPower
  change ENNReal.ofReal (Real.exp (-x)*x^(m+1)) * ENNReal.ofReal (w^ℓ*Real.sqrt w) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-x)*x^(m+1)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1+|z|)^(ℓ+1))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp (-x)*x^(m+1))*B^(ℓ+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      dsimp [B]
      rw [mul_pow, show m+ℓ+2 = (m+1)+(ℓ+1) by omega, pow_add]
      ring

noncomputable def truncatedComponent (m ℓ : ℕ) (negative : Bool) (z R : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ioc (0 : ℝ) R, gammaKernel (m+1) x * branchPower negative ℓ (1-z*x)) /
    ((m+1).factorial : ℝ≥0∞)

/-- An explicit omission bound, the same for the two lateral components. -/
theorem component_truncation (m ℓ : ℕ) (negative : Bool) (z R : ℝ)
    (hR : (m+ℓ+2 : ℕ) < R) :
    truncatedComponent m ℓ negative z R ≤ twoFzeroComponent m ℓ negative z ∧
    twoFzeroComponent m ℓ negative z ≤ truncatedComponent m ℓ negative z R +
      ENNReal.ofReal (((1+|z|)^(ℓ+1)) *
        (Real.exp (-R)*R^(m+ℓ+2)/(1-((m+ℓ+2:ℕ):ℝ)/R))) /
        ((m+1).factorial : ℝ≥0∞) := by
  have hR1 : 1 ≤ R := by push_cast at hR; linarith
  have hR0 : 0 < R := by linarith
  let f : ℝ → ℝ≥0∞ := fun x => gammaKernel (m+1) x * branchPower negative ℓ (1-z*x)
  have hd : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_lt_of_ge hx.2) hy
  have hu : Ioc (0 : ℝ) R ∪ Ioi R = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact hx.1
      · exact hR0.trans hx
    · intro hx
      by_cases hh : x ≤ R
      · exact Or.inl ⟨hx,hh⟩
      · exact Or.inr (lt_of_not_ge hh)
  have htail :
      (∫⁻ x in Ioi R, f x) ≤
        ENNReal.ofReal (((1+|z|)^(ℓ+1)) *
          (Real.exp (-R)*R^(m+ℓ+2)/(1-((m+ℓ+2:ℕ):ℝ)/R))) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1+|z|)^(ℓ+1))]
    calc
      _ ≤ ENNReal.ofReal ((1+|z|)^(ℓ+1)) *
          ∫⁻ x in Ioi R, gammaKernel (m+ℓ+2) x := by
        rw [← lintegral_const_mul _ (measurable_gammaKernel (m+ℓ+2))]
        exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
          component_kernel_tail_bound m ℓ negative z (hR1.trans (show R < x from hx).le))
      _ ≤ _ := by gcongr; exact gammaKernel_tail (m+ℓ+2) hR0 hR
  change (∫⁻ x in Ioc (0 : ℝ) R, f x) / _ ≤ (∫⁻ x in Ioi (0 : ℝ), f x) / _ ∧ _
  refine ⟨ENNReal.div_le_div_right (lintegral_mono_set Ioc_subset_Ioi_self) _, ?_⟩
  change (∫⁻ x in Ioi (0 : ℝ), f x) / _ ≤ (∫⁻ x in Ioc (0 : ℝ) R, f x) / _ + _
  rw [← hu, lintegral_union measurableSet_Ioi hd, ENNReal.add_div]
  exact add_le_add_right (ENNReal.div_le_div_right htail _) _

theorem fluidMoment_integrates_component (m ℓ : ℕ) (negative : Bool) (α ε : ℝ) :
    fluidMoment m ℓ negative α ε =
      ∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
        twoFzeroComponent m ℓ negative ((t-1)/ε) := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun t x =>
    gammaKernel (m+1) x * branchPower negative ℓ (1-((t-1)/ε)*x)
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ =>
      gammaKernel (m+1) z.2 * branchPower negative ℓ (1-((z.1-1)/ε)*z.2))
    exact ((measurable_gammaKernel _).comp measurable_snd).mul
      ((measurable_branchPower negative ℓ).comp
        (show Measurable (fun z : ℝ × ℝ => 1-((z.1-1)/ε)*z.2) by fun_prop))
  have hg : Measurable (fun t : ℝ => ∫⁻ x in Ioi (0 : ℝ), f t x) :=
    hf.lintegral_prod_right
  have hh : Measurable (fun t : ℝ => ENNReal.ofReal (t^m) *
      ∫⁻ x in Ioi (0 : ℝ), f t x) := by fun_prop
  change (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
      ∫⁻ x in Ioi (0 : ℝ), f t x) / _ =
    ∫⁻ t in Ioo (0 : ℝ) α,
      ENNReal.ofReal (t^m) * ((∫⁻ x in Ioi (0 : ℝ), f t x) / ((m+1).factorial : ℝ≥0∞))
  simpa only [div_eq_mul_inv, ← mul_assoc] using
    (lintegral_mul_const (μ := volume.restrict (Ioo (0 : ℝ) α))
      (((m+1).factorial : ℝ≥0∞)⁻¹) hh).symm

/-- The Gamma representation gives a controlled truncated integral for either
lateral component. The moment reduces to an expectation under independent
Gamma and exponential weights, with an (m)-independent kernel at `α=1`. -/
theorem main :
    (∀ (m ℓ : ℕ) (negative : Bool) (z R : ℝ), (m+ℓ+2 : ℕ) < R →
      truncatedComponent m ℓ negative z R ≤ twoFzeroComponent m ℓ negative z ∧
      twoFzeroComponent m ℓ negative z ≤ truncatedComponent m ℓ negative z R +
        ENNReal.ofReal (((1+|z|)^(ℓ+1)) *
          (Real.exp (-R)*R^(m+ℓ+2)/(1-((m+ℓ+2:ℕ):ℝ)/R))) /
          ((m+1).factorial : ℝ≥0∞)) ∧
    (∀ (m ℓ : ℕ) (negative : Bool) (α ε : ℝ), 0 < α → 0 < ε →
      (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
        twoFzeroComponent m ℓ negative ((t-1)/ε)) =
      ENNReal.ofReal (α^(m+1)) *
        (∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          gammaKernel m y * gammaKernel 0 s *
          branchPower negative ℓ (1+(s+(1-α)*y)/ε)) /
        ((m+1).factorial : ℝ≥0∞)) ∧
    (∀ (m ℓ : ℕ) (negative : Bool) (ε : ℝ), 0 < ε →
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t^m) *
        twoFzeroComponent m ℓ negative ((t-1)/ε)) =
      (∫⁻ s in Ioi (0 : ℝ), gammaKernel 0 s * branchPower negative ℓ (1+s/ε)) /
        ((m : ℝ≥0∞)+1)) := by
  refine ⟨component_truncation, ?_, ?_⟩
  · intro m ℓ negative α ε ha _
    rw [← fluidMoment_integrates_component]
    exact fluidMoment_reduction m ℓ negative ha
  · intro m ℓ negative ε _
    rw [← fluidMoment_integrates_component]
    exact fluidMoment_unit m ℓ negative ε

#print axioms main

end OMA.S_mo_282060

import PlanarScalar

/-! The key concave-roof estimate and the four weighted integrals in the planar bound. -/

namespace PlanarReflection
open Set MeasureTheory

/-- In physical horizontal coordinates, an equality of the roofs at `t` controls the
entire left wing. Only concavity on the displayed closed intervals is required. -/
theorem left_wing_secant {F G : ℝ → ℝ} {c r t z : ℝ}
    (ht : -c < t) (ht' : t < c) (hz : 0 ≤ z) (hz' : z ≤ r)
    (hf : ConcaveOn ℝ (Icc (-c-r) c) F) (hg : ConcaveOn ℝ (Icc t (c+r)) G)
    (contact : F t = G t) :
    F (-c-z) + G (c+z) ≤ F (-c) + G c - z*((F c-G c)/(c-t)) := by
  rcases hz.eq_or_lt with h|h
  · subst z; simp
  have h1 := hf.slope_anti_adjacent (x := -c-z) (y := -c) (z := t)
    ⟨by linarith,by linarith⟩ ⟨by linarith,ht'.le⟩ (by linarith) ht
  have h2 := hf.slope_anti_adjacent (x := -c) (y := t) (z := c)
    ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ ht ht'
  have h3 := hg.slope_anti_adjacent (x := t) (y := c) (z := c+z)
    ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ ht' (by linarith)
  have hF := h2.trans h1
  rw [show -c-(-c-z)=z by ring] at hF
  rw [show c+z-c=z by ring] at h3
  have hF' := (le_div_iff₀ h).1 hF
  have hG' := (div_le_iff₀ h).1 h3
  rw [contact] at hF'
  have hcomb : ((G c-G t)/(c-t))*z-((F c-G t)/(c-t))*z = -z*((F c-G c)/(c-t)) := by ring
  linarith only [hF',hG',hcomb]

private theorem affine_integral (a b c d e : ℝ) :
    (∫ x in (0:ℝ)..e, (a+b*x)*(c+d*x)) = a*c*e + (a*d+b*c)*e^2/2 + b*d*e^3/3 := by
  let P (x : ℝ) := a*c*x + (a*d+b*c)*x^2/2 + b*d*x^3/3
  have hd (x : ℝ) : HasDerivAt P ((a+b*x)*(c+d*x)) x := by
    dsimp [P]
    have hp := ((((hasDerivAt_id x).const_mul (a*c)).add (((hasDerivAt_pow 2 x).const_mul (a*d+b*c)).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul (b*d)).div_const 3))
    convert! hp using 1
    simp
    ring
  have hcont : Continuous (fun x : ℝ => (a+b*x)*(c+d*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable ..)]
  simp [P]

/-- Six times the positive contributions minus the two negative bounds gives exactly J.
All four signs are fixed before any simplification of the rational expression. -/
theorem signed_moments_eq (c r τ β : ℝ) (hr : 0 < r) (ht : 0 < τ) (hb : 0 < β) :
    let γ := r/τ
    let T := 1+r-β
    6*((∫ z in (0:ℝ)..1, (c+z)*(1-z)) + (∫ z in (0:ℝ)..γ, (c-z)*(1-z/γ)) -
      (∫ z in (0:ℝ)..r, (c+z)*(τ-z/β)) - (∫ z in (0:ℝ)..T, (c-z)*(T-z))) = momentBound c r τ β := by
  dsimp only
  let γ := r/τ
  let T := 1+r-β
  have right := affine_integral c 1 1 (-1) 1
  have cap := affine_integral c (-1) 1 (-1/γ) γ
  have left := affine_integral c 1 τ (-1/β) r
  have central := affine_integral c (-1) T (-1) T
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at right cap left central
  simp_rw [show ∀ z : ℝ, -1/γ*z=-(z/γ) by intro; ring] at cap
  simp_rw [show ∀ z : ℝ, -1/β*z=-(z/β) by intro; ring] at left
  simp only [← sub_eq_add_neg] at cap left
  rw [right,cap,left,central]
  dsimp [momentBound,γ,T]
  field_simp [hr.ne',ht.ne',hb.ne']
  ring

#print axioms left_wing_secant
#print axioms signed_moments_eq

noncomputable def componentMoment (c x : ℝ) : ℝ := c*x^2/2-x^3/6

private theorem componentMoment_nonneg {c x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ c) :
    0 ≤ componentMoment c x := by
  unfold componentMoment
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 3*c-x by linarith)]

private theorem componentMoment_add {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x+y ≤ c) :
    componentMoment c x + componentMoment c y ≤ componentMoment c (x+y) := by
  unfold componentMoment
  nlinarith only [mul_nonneg (mul_nonneg hx hy) (show 0 ≤ c-(x+y)/2 by linarith)]

theorem componentMoment_strictMono {c x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ c) :
    componentMoment c x < componentMoment c y := by
  have h := componentMoment_add hx (sub_pos.mpr hxy).le (show x+(y-x) ≤ c by linarith)
  rw [show x+(y-x)=y by ring] at h
  have p : 0 < componentMoment c (y-x) := by
    unfold componentMoment
    nlinarith only [mul_pos (sq_pos_of_pos (sub_pos.mpr hxy)) (show 0 < 3*c-(y-x) by linarith)]
  linarith

/-- Arbitrarily many mismatch intervals are covered by the single triangle bound if all
finite subsums of their lengths are at most `B`. -/
theorem componentMoment_family {ι : Type*} {c B : ℝ} (hBc : B ≤ c) (ℓ : ι → ℝ)
    (hℓ : ∀ i, 0 ≤ ℓ i) (hB : ∀ s : Finset ι, ∑ i ∈ s, ℓ i ≤ B) :
    Summable (fun i => componentMoment c (ℓ i)) ∧ ∑' i, componentMoment c (ℓ i) ≤ componentMoment c B := by
  classical
  have join (s : Finset ι) : (∑ i ∈ s, componentMoment c (ℓ i)) ≤ componentMoment c (∑ i ∈ s,ℓ i) := by
    induction s using Finset.induction_on with
    | empty => simp [componentMoment]
    | insert i s hi ih =>
      have h := (hB (insert i s)).trans hBc
      rw [Finset.sum_insert hi] at h
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (add_le_add le_rfl ih).trans (componentMoment_add (hℓ i) (Finset.sum_nonneg (fun j _ => hℓ j)) h)
  have bound (s : Finset ι) : (∑ i ∈ s, componentMoment c (ℓ i)) ≤ componentMoment c B := by
    apply (join s).trans
    rcases (hB s).lt_or_eq with h|h
    · exact (componentMoment_strictMono (Finset.sum_nonneg (fun j _ => hℓ j)) h hBc).le
    · rw [h]
  have nonneg : 0 ≤ (fun i => componentMoment c (ℓ i)) := fun i => by
    have hi : ℓ i ≤ B := by simpa using hB {i}
    exact componentMoment_nonneg (hℓ i) (hi.trans hBc)
  exact ⟨summable_of_sum_le nonneg bound,Real.tsum_le_of_sum_le nonneg bound⟩

#print axioms componentMoment_family

/-- The local coordinate starts at the left endpoint of a positive component or at the
right endpoint of a negative component. `x` is its abscissa after this sign normalization. -/
theorem component_negative_integral {H : ℝ → ℝ} {a c ℓ : ℝ}
    (ha : -c ≤ a) (hl : 0 ≤ ℓ) (hlc : ℓ ≤ c)
    (hH : ∀ z ∈ Icc 0 ℓ, 0 ≤ H z ∧ H z ≤ ℓ-z)
    (hi : IntervalIntegrable (fun z => max (-(a+z)*H z) 0) volume 0 ℓ) :
    (∫ z in (0:ℝ)..ℓ, max (-(a+z)*H z) 0) ≤ componentMoment c ℓ := by
  have hc : Continuous (fun z : ℝ => (c-z)*(ℓ-z)) := by fun_prop
  have eq := affine_integral c (-1) ℓ (-1) ℓ
  simp only [neg_one_mul,← sub_eq_add_neg] at eq
  calc
    _ ≤ ∫ z in (0:ℝ)..ℓ, (c-z)*(ℓ-z) := by
      apply intervalIntegral.integral_mono_on hl hi (hc.intervalIntegrable ..)
      intro z hz
      obtain ⟨hlo,hhi⟩ := hH z hz
      have hcz : 0 ≤ c-z := sub_nonneg.mpr (hz.2.trans hlc)
      apply max_le
      · exact (mul_le_mul_of_nonneg_right (show -(a+z) ≤ c-z by linarith) hlo).trans
          (mul_le_mul_of_nonneg_left hhi hcz)
      · exact mul_nonneg hcz (sub_nonneg.mpr hz.2)
    _ = _ := by rw [eq]; unfold componentMoment; ring

#print axioms component_negative_integral
end PlanarReflection

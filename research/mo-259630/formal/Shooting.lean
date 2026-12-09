import Mathlib

open Set Filter
open scoped Topology

namespace OMA.S_mo_259630

/-- An exit witness has reached its own exterior while remaining strictly
safe from the opposite boundary throughout the finite time interval. -/
def finiteExit (exterior safe : Set (ℝ × ℝ)) (start slope : ℝ) : Prop :=
  ∃ t, start ≤ t ∧ (slope,t) ∈ exterior ∧
    ∀ r ∈ Icc start t, (slope,r) ∈ safe

theorem finiteExit_isOpen {exterior safe : Set (ℝ × ℝ)}
    (he : IsOpen exterior) (hs : IsOpen safe) (start : ℝ) :
    IsOpen {slope | finiteExit exterior safe start slope} := by
  rw [isOpen_iff_mem_nhds]
  rintro slope ⟨t, ht, hw, hall⟩
  have hev : ∀ᶠ z : ℝ in 𝓝 slope, (z,t) ∈ exterior :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually (he.mem_nhds hw))
  have hsv : ∀ᶠ z : ℝ in 𝓝 slope, ∀ r ∈ Icc start t, (z,r) ∈ safe :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun r hr =>
      hs.mem_nhds (hall r hr)
  filter_upwards [hev, hsv] with z hz hallz
  exact ⟨t, ht, hz, hallz⟩

theorem oppositeExits_disjoint
    {upper lower upperSafe lowerSafe : Set (ℝ × ℝ)}
    (hu : Disjoint upper lowerSafe) (hl : Disjoint lower upperSafe) (start : ℝ) :
    Disjoint {s | finiteExit upper upperSafe start s}
      {s | finiteExit lower lowerSafe start s} := by
  refine Set.disjoint_left.mpr ?_
  rintro slope ⟨t, ht, hut, hsu⟩ ⟨r, hr, hlr, hsl⟩
  rcases le_total t r with h|h
  · exact Set.disjoint_left.mp hu hut (hsl t ⟨ht,h⟩)
  · exact Set.disjoint_left.mp hl hlr (hsu r ⟨hr,h⟩)

/-- Opposite open exit sets cannot cover a connected slope bracket. -/
theorem nonexit_of_opposite_endpoints {lower upper : Set ℝ} (hl : IsOpen lower)
    (hu : IsOpen upper) (hdis : Disjoint lower upper) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ lower) (hb : b ∈ upper) :
    ∃ s ∈ Ioo a b, s ∉ lower ∧ s ∉ upper := by
  by_contra! hall
  have cover : Icc a b ⊆ lower ∪ upper := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h|hs₁
    · exact Or.inl (h ▸ ha)
    rcases eq_or_lt_of_le hs.2 with h|hs₂
    · exact Or.inr (h.symm ▸ hb)
    · exact or_iff_not_imp_left.mpr (hall s ⟨hs₁,hs₂⟩)
  have he : Icc a b ∩ (lower ∩ upper) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hdis, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc lower upper hl hu cover he
    with h|h
  · exact Set.disjoint_left.mp hdis (h ⟨hab, le_rfl⟩) hb
  · exact Set.disjoint_left.mp hdis ha (h ⟨le_rfl, hab⟩)

def above (domain : Set (ℝ × ℝ)) (y : ℝ × ℝ → ℝ) (face : ℝ → ℝ) :
    Set (ℝ × ℝ) :=
  {p | p ∈ domain ∧ face p.2 < y p}

def below (domain : Set (ℝ × ℝ)) (y : ℝ × ℝ → ℝ) (face : ℝ → ℝ) :
    Set (ℝ × ℝ) :=
  {p | p ∈ domain ∧ y p < face p.2}

theorem above_isOpen {domain : Set (ℝ × ℝ)} (hd : IsOpen domain) {y : ℝ × ℝ → ℝ}
    (hy : ContinuousOn y domain) {face : ℝ → ℝ} (hf : Continuous face) :
    IsOpen (above domain y face) := by
  have h := (hy.sub (hf.comp continuous_snd).continuousOn).isOpen_inter_preimage hd
    (isOpen_Ioi (a := (0 : ℝ)))
  simpa [above, inter_def, sub_pos] using h

theorem below_isOpen {domain : Set (ℝ × ℝ)} (hd : IsOpen domain) {y : ℝ × ℝ → ℝ}
    (hy : ContinuousOn y domain) {face : ℝ → ℝ} (hf : Continuous face) :
    IsOpen (below domain y face) := by
  have h := ((hf.comp continuous_snd).continuousOn.sub hy).isOpen_inter_preimage hd
    (isOpen_Ioi (a := (0 : ℝ)))
  simpa [below, inter_def, sub_pos] using h

/-- The nonexit principle allows a proper open domain, such as the maximal
flow domain of an ODE with finite-time blowup for other initial conditions. -/
theorem tube_nonexit {domain : Set (ℝ × ℝ)} (hd : IsOpen domain) {y : ℝ × ℝ → ℝ}
    (hy : ContinuousOn y domain) {lower upper : ℝ → ℝ}
    (hl : Continuous lower) (hu : Continuous upper)
    {start a b : ℝ} (hab : a ≤ b)
    (ha : finiteExit (below domain y lower) (below domain y upper) start a)
    (hb : finiteExit (above domain y upper) (above domain y lower) start b) :
    ∃ slope ∈ Ioo a b,
      ¬finiteExit (below domain y lower) (below domain y upper) start slope ∧
      ¬finiteExit (above domain y upper) (above domain y lower) start slope := by
  apply nonexit_of_opposite_endpoints
    (finiteExit_isOpen (below_isOpen hd hy hl) (below_isOpen hd hy hu) start)
    (finiteExit_isOpen (above_isOpen hd hy hu) (above_isOpen hd hy hl) start) _ hab ha hb
  apply oppositeExits_disjoint
  · exact Set.disjoint_left.mpr fun p hp hq => (not_lt_of_ge hq.2.le) hp.2
  · exact Set.disjoint_left.mpr fun p hp hq => (not_lt_of_ge hq.2.le) hp.2

/-- Fixed-width confinement implies the specified square-root asymptotic. -/
theorem sqrt_tube_tendsto (y : ℝ → ℝ) (start C : ℝ) (hC : 0 ≤ C)
    (ht : ∀ x ≥ start, |y x - Real.sqrt x| ≤ C) :
    Tendsto (fun x => y x / Real.sqrt x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := C/ε+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max start (B^2), fun x hx => ?_⟩
  have hxs : start ≤ x := (le_max_left _ _).trans hx
  have hxB : B^2 ≤ x := (le_max_right _ _).trans hx
  have hsB : B ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxB
  have hpos : 0 < Real.sqrt x := hB.trans_le hsB
  rw [Real.dist_eq, show y x / Real.sqrt x - 1 = (y x - Real.sqrt x) / Real.sqrt x by
    field_simp [hpos.ne'], abs_div, abs_of_pos hpos]
  apply (div_lt_iff₀ hpos).mpr
  refine (ht x hxs).trans_lt ?_
  have hm := mul_le_mul_of_nonneg_left hsB hε.le
  have hCε : ε*B = C+ε := by dsimp [B]; field_simp [hε.ne']
  linarith

/-- A first upper contact with positive second derivative is transverse and
has points strictly above the contact level immediately to its right. -/
theorem first_upper_contact {f : ℝ → ℝ} {a t d : ℝ} (hat : a < t)
    (h₁ : HasDerivAt f d t) (h₂ : 0 < deriv (deriv f) t)
    (hin : ∀ x ∈ Ico a t, f x < f t) :
    0 < d ∧ ∀ᶠ x in 𝓝[>] t, f t < f x := by
  have hleft := (hasDerivAt_iff_tendsto_slope_left_right.mp h₁).1
  have hd : 0 ≤ d := ge_of_tendsto hleft (by
    filter_upwards [Ico_mem_nhdsLT hat] with x hx
    rw [slope_def_field]
    apply div_nonneg_of_nonpos
    · exact (sub_neg.mpr (hin x hx)).le
    · exact (sub_neg.mpr hx.2).le)
  have hd0 : d ≠ 0 := by
    intro hz
    have hm := isLocalMin_of_deriv_deriv_pos h₂ (h₁.deriv.trans hz) h₁.continuousAt
    change ∀ᶠ x in 𝓝 t, f t ≤ f x at hm
    have hw : ∀ᶠ x in 𝓝[<] t, x ∈ Ico a t := Ico_mem_nhdsLT hat
    obtain ⟨x, hx, h⟩ := (hw.and (hm.filter_mono nhdsWithin_le_nhds)).exists
    exact (not_lt_of_ge h) (hin x hx)
  have hdp : 0 < d := lt_of_le_of_ne hd hd0.symm
  refine ⟨hdp, ?_⟩
  have hright := (hasDerivAt_iff_tendsto_slope_left_right.mp h₁).2
  filter_upwards [hright.eventually (Ioi_mem_nhds hdp), self_mem_nhdsWithin] with x hp hx
  have hs : 0 < x-t := sub_pos.mpr hx
  change 0 < slope f t x at hp
  rw [slope_def_field] at hp
  exact sub_pos.mp (by simpa using (lt_div_iff₀ hs).mp hp)

/-- At either face, the ODE acceleration points out of the tube relative to
the face's acceleration `-1/(4*(sqrt x)^3)`. -/
theorem painleve_tube_acceleration {x : ℝ} (hx : 8 ≤ x) :
    (Real.sqrt x-1)^2-x + 1/(4*(Real.sqrt x)^3) < 0 ∧
    0 < (Real.sqrt x+1)^2-x + 1/(4*(Real.sqrt x)^3) := by
  have hx0 : 0 ≤ x := by linarith
  have h2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq := Real.sq_sqrt hx0
  have hd0 : 0 < 4*(Real.sqrt x)^3 := by have := h2; positivity
  have hpow : (2 : ℝ)^3 ≤ (Real.sqrt x)^3 := pow_le_pow_left₀ (by norm_num) h2 _
  have hd1 : 1 ≤ 4*(Real.sqrt x)^3 := by linarith
  have hdiv : 1/(4*(Real.sqrt x)^3) ≤ 1 := (div_le_one hd0).mpr hd1
  have hdiv0 : 0 < 1/(4*(Real.sqrt x)^3) := by positivity
  constructor <;> nlinarith

private theorem sqrt_rate_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => 1/(2*Real.sqrt x)) (-1/(4*(Real.sqrt t)^3)) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hb := ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 : ℝ)).inv
    (by positivity : 2*Real.sqrt t ≠ 0)
  have hfun : (fun x : ℝ => 1/(2*Real.sqrt x)) = (fun x : ℝ => 2*Real.sqrt x)⁻¹ := by
    funext x
    exact one_div _
  have hd : (-1 : ℝ)/(4*(Real.sqrt t)^3) =
      -(2*(1/(2*Real.sqrt t)))/(2*Real.sqrt t)^2 := by
    field_simp [hs.ne'] <;> ring
  rw [hfun, hd]
  exact hb

/-- A trajectory that first reaches the upper square-root face crosses it
strictly. Here `v` is the local trajectory derivative. -/
theorem painleve_upper_contact {y v : ℝ → ℝ} {a t : ℝ}
    (hat : a < t) (ht : 8 ≤ t)
    (hy : ∀ᶠ x in 𝓝 t, HasDerivAt y (v x) x)
    (hv : HasDerivAt v ((y t)^2-t) t) (heq : y t = Real.sqrt t+1)
    (hin : ∀ x ∈ Ico a t, y x < Real.sqrt x+1) :
    0 < v t - 1/(2*Real.sqrt t) ∧ ∀ᶠ x in 𝓝[>] t, Real.sqrt x+1 < y x := by
  have ht0 : 0 < t := by linarith
  let f : ℝ → ℝ := fun x => y x-(Real.sqrt x+1)
  have hy₀ : HasDerivAt y (v t) t := hy.self_of_nhds
  have hf : HasDerivAt f (v t-1/(2*Real.sqrt t)) t :=
    hy₀.sub ((Real.hasDerivAt_sqrt ht0.ne').add_const 1)
  have hd₁ : deriv f =ᶠ[𝓝 t] fun x => v x-1/(2*Real.sqrt x) := by
    filter_upwards [hy, Ioi_mem_nhds ht0] with x hx hx0
    exact (hx.sub ((Real.hasDerivAt_sqrt (show 0 < x from hx0).ne').add_const 1)).deriv
  have hd₂ : HasDerivAt (deriv f)
      ((y t)^2-t - (-1/(4*(Real.sqrt t)^3))) t :=
    (hv.sub (sqrt_rate_derivative ht0)).congr_of_eventuallyEq hd₁
  have hpos : 0 < deriv (deriv f) t := by
    rw [hd₂.deriv, heq, neg_div, sub_neg_eq_add]
    exact (painleve_tube_acceleration ht).2
  have hleft : ∀ x ∈ Ico a t, f x < f t := by
    intro x hx
    dsimp [f]
    rw [heq, sub_self]
    exact sub_neg.mpr (hin x hx)
  obtain ⟨hd, hx⟩ := first_upper_contact hat hf hpos hleft
  refine ⟨hd, hx.mono fun x hx' => ?_⟩
  change y t-(Real.sqrt t+1) < y x-(Real.sqrt x+1) at hx'
  simpa [heq, sub_pos] using hx'

theorem painleve_lower_contact {y v : ℝ → ℝ} {a t : ℝ}
    (hat : a < t) (ht : 8 ≤ t)
    (hy : ∀ᶠ x in 𝓝 t, HasDerivAt y (v x) x)
    (hv : HasDerivAt v ((y t)^2-t) t) (heq : y t = Real.sqrt t-1)
    (hin : ∀ x ∈ Ico a t, Real.sqrt x-1 < y x) :
    0 < 1/(2*Real.sqrt t) - v t ∧ ∀ᶠ x in 𝓝[>] t, y x < Real.sqrt x-1 := by
  have ht0 : 0 < t := by linarith
  let f : ℝ → ℝ := fun x => Real.sqrt x-1-y x
  have hy₀ : HasDerivAt y (v t) t := hy.self_of_nhds
  have hf : HasDerivAt f (1/(2*Real.sqrt t)-v t) t :=
    ((Real.hasDerivAt_sqrt ht0.ne').sub_const 1).sub hy₀
  have hd₁ : deriv f =ᶠ[𝓝 t] fun x => 1/(2*Real.sqrt x)-v x := by
    filter_upwards [hy, Ioi_mem_nhds ht0] with x hx hx0
    exact (((Real.hasDerivAt_sqrt (show 0 < x from hx0).ne').sub_const 1).sub hx).deriv
  have hd₂ : HasDerivAt (deriv f)
      ((-1/(4*(Real.sqrt t)^3)) - ((y t)^2-t)) t :=
    ((sqrt_rate_derivative ht0).sub hv).congr_of_eventuallyEq hd₁
  have hpos : 0 < deriv (deriv f) t := by
    rw [hd₂.deriv, heq, neg_div]
    linarith [(painleve_tube_acceleration ht).1]
  have hleft : ∀ x ∈ Ico a t, f x < f t := by
    intro x hx
    dsimp [f]
    rw [heq, sub_self]
    exact sub_neg.mpr (hin x hx)
  obtain ⟨hd, hx⟩ := first_upper_contact hat hf hpos hleft
  refine ⟨hd, hx.mono fun x hx' => ?_⟩
  change Real.sqrt t-1-y t < Real.sqrt x-1-y x at hx'
  simpa [heq, sub_pos] using hx'

#print axioms tube_nonexit
#print axioms sqrt_tube_tendsto
#print axioms first_upper_contact
#print axioms painleve_tube_acceleration
#print axioms painleve_upper_contact
#print axioms painleve_lower_contact

end OMA.S_mo_259630

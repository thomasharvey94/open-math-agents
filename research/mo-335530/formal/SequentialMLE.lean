import Mathlib

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_335530

/-- The observed score difference is exactly a curvature times the estimate
displacement. This is the samplewise step in the sequential expansion. -/
theorem score_mean_value (score curvature : ℝ → ℝ) (θ estimate : ℝ)
    (hderiv : ∀ x ∈ uIcc θ estimate, HasDerivAt score (-(curvature x)) x)
    (hscore : score estimate = 0) :
    ∃ c ∈ uIcc θ estimate, curvature c * (estimate-θ) = score θ := by
  rcases lt_trichotomy θ estimate with h|h|h
  · have hsub : Icc θ estimate = uIcc θ estimate := (uIcc_of_le h.le).symm
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope score (fun x => -curvature x) h
      (fun x hx => (hderiv x (hsub ▸ hx)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (hsub ▸ Ioo_subset_Icc_self hx))
    refine ⟨c, hsub ▸ Ioo_subset_Icc_self hc, ?_⟩
    rw [hscore, zero_sub, eq_div_iff (sub_ne_zero.mpr h.ne')] at hd
    linarith
  · subst estimate
    exact ⟨θ, left_mem_uIcc, by simp [hscore]⟩
  · have hsub : Icc estimate θ = uIcc θ estimate := (uIcc_of_ge h.le).symm
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope score (fun x => -curvature x) h
      (fun x hx => (hderiv x (hsub ▸ hx)).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (hsub ▸ Ioo_subset_Icc_self hx))
    refine ⟨c, hsub ▸ Ioo_subset_Icc_self hc, ?_⟩
    rw [hscore, sub_zero, eq_div_iff (sub_ne_zero.mpr h.ne')] at hd
    linarith

/-- Replacing observed curvature by nominal information incurs an explicitly
bounded score-to-fit error. -/
theorem score_error_bound {information curvature κ drift score displacement : ℝ}
    (hi : 0 < information) (hκ : 0 < κ) (hc : κ ≤ curvature)
    (hd : |curvature-information| ≤ drift)
    (hs : curvature*displacement = score) :
    |displacement-score/information| ≤ drift*|score|/(κ*information) := by
  have hcp : 0 < curvature := hκ.trans_le hc
  have hθ : displacement = score/curvature := by
    apply (eq_div_iff hcp.ne').mpr
    simpa [mul_comm] using hs
  have hδ : 0 ≤ drift := (abs_nonneg _).trans hd
  rw [hθ, show score/curvature-score/information =
    score*(information-curvature)/(curvature*information) by field_simp,
    abs_div, abs_mul, abs_of_pos (mul_pos hcp hi), abs_sub_comm information curvature]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hκ hi) (mul_le_mul_of_nonneg_right hc hi.le))
  rw [mul_comm drift]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    (mul_nonneg hcp.le hi.le)

noncomputable def prefixMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun k => |a k|)

theorem le_prefixMax (a : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : |a k| ≤ prefixMax a n :=
  Finset.le_sup' (f := fun i => |a i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem prefixMax_le (a : ℕ → ℝ) (n : ℕ) (x : ℝ) (h : ∀ k ≤ n, |a k| ≤ x) :
    prefixMax a n ≤ x := by
  unfold prefixMax
  rw [Finset.sup'_le_iff]
  exact fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem prefixMax_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ prefixMax a n :=
  (abs_nonneg (a 0)).trans (le_prefixMax a (Nat.zero_le n))

theorem prefixMax_measurable {Ω : Type*} [MeasurableSpace Ω]
    {a : ℕ → Ω → ℝ} (ha : ∀ k, Measurable (a k)) (n : ℕ) :
    Measurable (fun ω => prefixMax (fun k => a k ω) n) := by
  unfold prefixMax
  exact Finset.measurable_range_sup'' (fun k _ => (ha k).abs)

/-- The part of a scaled prefix before K is controlled separately, so no
uniform approximation of small-sample estimators is required. -/
theorem prefixMax_product_split (a b : ℕ → ℝ) {n K : ℕ} {r A ε : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hε : 0 < ε)
    (hearly : prefixMax (fun k => a k*b k) K / r < ε/2)
    (hscore : prefixMax b n / r ≤ A)
    (htail : ∀ k ≥ K, |a k| < ε/(2*A)) :
    prefixMax (fun k => a k*b k) n / r < ε := by
  rw [div_lt_iff₀ hr]
  have hp : ∃ k ≤ n, prefixMax (fun k => a k*b k) n = |a k*b k| := by
    obtain ⟨k,hk,hmax⟩ := (Finset.le_sup'_iff
      (s := Finset.range (n+1)) (f := fun k => |a k*b k|)
      Finset.nonempty_range_add_one).mp (le_refl (prefixMax (fun k => a k*b k) n))
    exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk),
      le_antisymm hmax (le_prefixMax (fun k => a k*b k)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))⟩
  obtain ⟨k,hkn,hk⟩ := hp
  rw [hk]
  by_cases h : k ≤ K
  · refine (le_prefixMax (fun k => a k*b k) h).trans_lt ?_
    have h' := (div_lt_iff₀ hr).mp hearly
    linarith [mul_pos hε hr]
  · have ht := (htail k (by omega)).le
    have hb := (le_prefixMax b hkn).trans ((div_le_iff₀ hr).mp hscore)
    rw [abs_mul]
    calc
      |a k| * |b k| ≤ ε/(2*A)*(A*r) :=
        mul_le_mul ht hb (abs_nonneg _) (by positivity)
      _ = ε*r/2 := by field_simp [hA.ne']
      _ < _ := by linarith [mul_pos hε hr]

/-- Almost sure convergence of the inverse-curvature error and tightness of
the normalized score maximum imply a uniform error tending to zero in
probability. No maximum-likelihood expansion is required for a fixed prefix. -/
theorem uniform_remainder_in_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a b : ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (ha : ∀ k, Measurable (a k)) (hb : ∀ k, Measurable (b k))
    (hr : ∀ n, 0 < r n) (hrTop : Tendsto r atTop atTop)
    (hzero : ∀ᵐ ω ∂μ, Tendsto (fun k => a k ω) atTop (𝓝 0))
    (htight : ∀ η > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ᶠ n in atTop, μ.real {ω | A < prefixMax (fun k => b k ω) n/r n} < η) :
    TendstoInMeasure μ
      (fun n ω => prefixMax (fun k => a k ω*b k ω) n/r n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨A,hA,hscore⟩ := htight (η/4) (by positivity)
  obtain ⟨bad,_,hbad,huniform⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun k => (ha k).stronglyMeasurable) stronglyMeasurable_const hzero
    (show 0 < η/4 by positivity)
  have hbad' : μ.real bad ≤ η/4 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (show 0 ≤ η/4 by positivity)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp huniform) (ε/(2*A)) (by positivity))
  let early : Ω → ℝ := fun ω => prefixMax (fun k => a k ω*b k ω) K
  have hearly : Measurable early :=
    prefixMax_measurable (fun k => (ha k).mul (hb k)) K
  have hconv : TendstoInMeasure μ (fun n ω => early ω/r n) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (hearly.div_const (r n)).aestronglyMeasurable
    · refine ae_of_all _ fun ω => ?_
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := early ω)).mul (tendsto_inv_atTop_zero.comp hrTop)
  have hmeasure := (tendstoInMeasure_iff_measureReal_dist.mp hconv)
    (ε/2) (by positivity)
  have hsmall : ∀ᶠ n in atTop, μ.real {ω | ε/2 ≤ early ω/r n} < η/4 := by
    have hv := hmeasure.eventually (Iio_mem_nhds (show 0 < η/4 by positivity))
    filter_upwards [hv] with n hn
    have hset : {ω | ε/2 ≤ dist (early ω/r n) 0} = {ω | ε/2 ≤ early ω/r n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (prefixMax_nonneg _ _) (hr n).le : 0 ≤ early ω/r n)]
    simpa only [hset] using hn
  filter_upwards [hscore,hsmall] with n hscoreN hsmallN
  let largeScore : Set Ω := {ω | A < prefixMax (fun k => b k ω) n/r n}
  let largeEarly : Set Ω := {ω | ε/2 ≤ early ω/r n}
  have hsub :
      {ω | ε ≤ dist (prefixMax (fun k => a k ω*b k ω) n/r n) 0} ⊆
        bad ∪ (largeScore ∪ largeEarly) := by
    intro ω hw
    by_contra! hmiss
    have hnot : ω ∉ bad ∧ ω ∉ largeScore ∧ ω ∉ largeEarly := by
      simpa only [Set.mem_union, not_or] using hmiss
    have haω (k : ℕ) (hk : K ≤ k) : |a k ω| < ε/(2*A) := by
      have h := hK k hk ω hnot.1
      simpa [Real.dist_eq, abs_sub_comm] using h
    have hbω : prefixMax (fun k => b k ω) n/r n ≤ A := le_of_not_gt hnot.2.1
    have hcω : early ω/r n < ε/2 := lt_of_not_ge hnot.2.2
    have hp := prefixMax_product_split (fun k => a k ω) (fun k => b k ω)
      (hr n) hA hε hcω hbω haω
    have hnon := div_nonneg (prefixMax_nonneg (fun k => a k ω*b k ω) n) (hr n).le
    have hw' : ε ≤ prefixMax (fun k => a k ω*b k ω) n/r n := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hnon] using hw
    exact (not_le_of_gt hp) hw'
  have hbound : μ.real {ω | ε ≤ dist (prefixMax (fun k => a k ω*b k ω) n/r n) 0} ≤
      μ.real bad + (μ.real largeScore + μ.real largeEarly) :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change μ.real largeScore < η/4 at hscoreN
  change μ.real largeEarly < η/4 at hsmallN
  linarith

theorem finite_prefix_vanish {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (d : ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (hd : ∀ k, Measurable (d k)) (hr : ∀ n, 0 < r n) (hrTop : Tendsto r atTop atTop)
    (hfin : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, d k ω = 0) :
    TendstoInMeasure μ (fun n ω => prefixMax (fun k => d k ω) n/r n) atTop
      (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((prefixMax_measurable hd n).div_const (r n)).aestronglyMeasurable
  · filter_upwards [hfin] with ω hω
    obtain ⟨K,hK⟩ := eventually_atTop.mp hω
    refine squeeze_zero (fun n => div_nonneg (prefixMax_nonneg _ _) (hr n).le)
      (fun n => ?_) (g := fun n => prefixMax (fun k => d k ω) K/r n) ?_
    · refine div_le_div_of_nonneg_right (prefixMax_le _ _ _ fun k _ => ?_) (hr n).le
      by_cases h : k ≤ K
      · exact le_prefixMax (fun k => d k ω) h
      · rw [hK k (by omega), abs_zero]
        exact prefixMax_nonneg _ _
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := prefixMax (fun k => d k ω) K)).mul
          (tendsto_inv_atTop_zero.comp hrTop)

/-- An eventually valid curvature equation for the accumulated estimate
displacement suffices for uniform approximation by the scaled score. -/
theorem sequential_score_remainder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (displacement score curvature : ℕ → Ω → ℝ)
    (r : ℕ → ℝ) (I : ℝ) (hI : 0 < I)
    (hm : ∀ k, Measurable (displacement k)) (hs : ∀ k, Measurable (score k))
    (hc : ∀ k, Measurable (curvature k))
    (hr : ∀ n, 0 < r n) (hrTop : Tendsto r atTop atTop)
    (hcurv : ∀ᵐ ω ∂μ, Tendsto (fun k => curvature k ω) atTop (𝓝 I))
    (hid : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, curvature k ω * displacement k ω = score k ω)
    (htight : ∀ η > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ᶠ n in atTop, μ.real {ω | A < prefixMax (fun k => score k ω) n/r n} < η) :
    TendstoInMeasure μ (fun n ω => prefixMax
      (fun k => displacement k ω-score k ω/I) n/r n) atTop (fun _ => 0) := by
  let a : ℕ → Ω → ℝ := fun k ω => (curvature k ω)⁻¹-I⁻¹
  let d : ℕ → Ω → ℝ := fun k ω => displacement k ω-(curvature k ω)⁻¹*score k ω
  have ha : ∀ k, Measurable (a k) := fun k => (hc k).inv.sub_const _
  have hd : ∀ k, Measurable (d k) := fun k => (hm k).sub ((hc k).inv.mul (hs k))
  have ha0 : ∀ᵐ ω ∂μ, Tendsto (fun k => a k ω) atTop (𝓝 0) := by
    filter_upwards [hcurv] with ω hω
    simpa [a] using (hω.inv₀ hI.ne').sub (tendsto_const_nhds (x := I⁻¹))
  have hdfin : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, d k ω = 0 := by
    filter_upwards [hcurv,hid] with ω hω heq
    have hpos := hω.eventually (Ioi_mem_nhds hI)
    filter_upwards [hpos,heq] with k hk hek
    have hk' : 0 < curvature k ω := hk
    have hh := congrArg (fun t : ℝ => (curvature k ω)⁻¹ * t) hek
    simp only [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at hh
    exact sub_eq_zero.mpr hh
  have h1 := uniform_remainder_in_measure μ a score r ha hs hr hrTop ha0 htight
  have h2 := finite_prefix_vanish μ d r hd hr hrTop hdfin
  rw [tendstoInMeasure_iff_measureReal_dist] at h1 h2 ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let B : ℕ → Ω → ℝ := fun n ω => prefixMax (fun k => a k ω*score k ω) n/r n
  let D : ℕ → Ω → ℝ := fun n ω => prefixMax (fun k => d k ω) n/r n
  let W : ℕ → Ω → ℝ := fun n ω => prefixMax
    (fun k => displacement k ω-score k ω/I) n/r n
  have hBN (n : ℕ) (ω : Ω) : 0 ≤ B n ω :=
    div_nonneg (prefixMax_nonneg _ _) (hr n).le
  have hDN (n : ℕ) (ω : Ω) : 0 ≤ D n ω :=
    div_nonneg (prefixMax_nonneg _ _) (hr n).le
  have hWN (n : ℕ) (ω : Ω) : 0 ≤ W n ω :=
    div_nonneg (prefixMax_nonneg _ _) (hr n).le
  have hBD (n : ℕ) (ω : Ω) : W n ω ≤ B n ω + D n ω := by
    dsimp [W, B, D]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (hr n).le
    refine prefixMax_le _ _ _ fun k hk => ?_
    have hsplit : displacement k ω-score k ω/I = a k ω*score k ω + d k ω := by
      dsimp [a,d]
      rw [div_eq_mul_inv]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add (le_prefixMax (fun l => a l ω*score l ω) hk)
        (le_prefixMax (fun l => d l ω) hk))
  have hbnd := (h1 (ε/2) (by positivity)).eventually
    (Iio_mem_nhds (show 0 < η/3 by positivity))
  have hdnd := (h2 (ε/2) (by positivity)).eventually
    (Iio_mem_nhds (show 0 < η/3 by positivity))
  filter_upwards [hbnd,hdnd] with n hb hd
  let U : Set Ω := {ω | ε/2 ≤ dist (B n ω) 0}
  let V : Set Ω := {ω | ε/2 ≤ dist (D n ω) 0}
  let E : Set Ω := {ω | ε ≤ dist (W n ω) 0}
  have hu : μ.real U < η/3 := hb
  have hv : μ.real V < η/3 := hd
  have hes : E ⊆ U ∪ V := by
    intro ω hω
    by_contra! hnot
    have h := hBD n ω
    have hω' : ε ≤ W n ω := by
      simpa only [E, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hWN n ω)]
        using hω
    have hu' : B n ω < ε/2 := by
      have hnotU : ω ∉ U := fun hu => hnot (Or.inl hu)
      simpa only [U, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hBN n ω),
        not_le] using hnotU
    have hv' : D n ω < ε/2 := by
      have hnotV : ω ∉ V := fun hv => hnot (Or.inr hv)
      simpa only [V, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hDN n ω),
        not_le] using hnotV
    linarith
  have he : μ.real E ≤ μ.real U + μ.real V :=
    (measureReal_mono hes (measure_ne_top μ _)).trans (measureReal_union_le U V)
  change dist (μ.real E) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

#print axioms score_mean_value
#print axioms score_error_bound
#print axioms uniform_remainder_in_measure
#print axioms sequential_score_remainder

end OMA.S_mo_335530

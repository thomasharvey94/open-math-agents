import OMAStatements.S_mo_335530

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_335530

/-- Uniform approximation is sufficient for approximation in J₁. -/
theorem j1Distance_le_uniform (x y : Path) :
    j1Distance x y ≤ ⨆ t : Time, edist (x t) (y t) := by
  calc
    j1Distance x y ≤ max
        (⨆ t : Time, edist (((OrderIso.refl Time) t : Time) : ℝ) (t : ℝ))
        (⨆ t : Time, edist (x t) (y ((OrderIso.refl Time) t))) :=
      iInf_le _ (OrderIso.refl Time)
    _ = _ := by simp

def finalTime : Time := ⟨1, by norm_num⟩

/-- Every admissible reparametrization fixes the final observation time. -/
theorem orderIso_finalTime (timeChange : Time ≃o Time) :
    timeChange finalTime = finalTime := by
  apply le_antisymm
  · exact (timeChange finalTime).2.2
  · obtain ⟨t, ht⟩ := timeChange.surjective finalTime
    calc
      finalTime = timeChange t := ht.symm
      _ ≤ timeChange finalTime := timeChange.monotone (show t ≤ finalTime from t.2.2)

theorem finalTime_edist_le_j1Distance (x y : Path) :
    edist (x finalTime) (y finalTime) ≤ j1Distance x y := by
  unfold j1Distance
  refine le_iInf fun timeChange => le_trans ?_ (le_max_right _ _)
  simpa only [orderIso_finalTime] using
    le_iSup (fun t : Time => edist (x t) (y (timeChange t))) finalTime

noncomputable def sequentialPath (n : ℕ) (θ : ℝ) (estimate : ℕ → ℝ) : Path :=
  fun t => (t : ℝ)*Real.sqrt n*(estimate ⌊(n : ℝ)*(t : ℝ)⌋₊-θ)

private theorem natFloor_clock_right (n : ℕ) (t : Time) :
    ∀ᶠ u : Time in 𝓝[Ioi t] t, ⌊(n : ℝ)*(u : ℝ)⌋₊ = ⌊(n : ℝ)*(t : ℝ)⌋₊ := by
  let clock : Time → ℝ := fun u => (n : ℝ)*(u : ℝ)
  have hc : Continuous clock := continuous_const.mul continuous_subtype_val
  have hm : Tendsto clock (𝓝[Ioi t] t) (𝓝[Ici (clock t)] (clock t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (u : ℝ) from hu.le) (by positivity)
  have h := tendsto_pure.mp ((tendsto_floor_right_pure_floor (clock t)).comp hm)
  filter_upwards [h] with u hu
  rw [← Int.floor_toNat, ← Int.floor_toNat]
  exact congrArg Int.toNat hu

private theorem natFloor_clock_left (n : ℕ) (hn : 0 < n) (t : Time) :
    ∀ᶠ u : Time in 𝓝[Iio t] t, ⌊(n : ℝ)*(u : ℝ)⌋₊ =
      (⌈(n : ℝ)*(t : ℝ)⌉-1).toNat := by
  let clock : Time → ℝ := fun u => (n : ℝ)*(u : ℝ)
  have hc : Continuous clock := continuous_const.mul continuous_subtype_val
  have hm : Tendsto clock (𝓝[Iio t] t) (𝓝[Iio (clock t)] (clock t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_lt_mul_of_pos_left (show (u : ℝ) < (t : ℝ) from hu)
      (Nat.cast_pos.mpr hn)
  have h := tendsto_pure.mp ((tendsto_floor_left_pure_ceil_sub_one (clock t)).comp hm)
  filter_upwards [h] with u hu
  rw [← Int.floor_toNat]
  exact congrArg Int.toNat hu

/-- The exact time factor and floor in the source yield a càdlàg path even
when the finite list of estimates is arbitrary. -/
theorem sequentialPath_cadlag (n : ℕ) (θ : ℝ) (estimate : ℕ → ℝ) :
    IsCadlag (sequentialPath n θ estimate) := by
  let cap := ∑ k ∈ Finset.range (n+1), |estimate k-θ|
  have hcap : 0 ≤ cap := Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨⟨Real.sqrt n*cap, by positivity, ?_⟩, ?_, ?_⟩
  · intro t
    have ht : (t : ℝ) ≤ 1 := t.2.2
    have hk : ⌊(n : ℝ)*(t : ℝ)⌋₊ ≤ n := by
      simpa using Nat.floor_mono
        (show (n : ℝ)*(t : ℝ) ≤ (n : ℝ) by
          simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n))
    have hin : ⌊(n : ℝ)*(t : ℝ)⌋₊ ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hsum : |estimate ⌊(n : ℝ)*(t : ℝ)⌋₊-θ| ≤ cap :=
      Finset.single_le_sum (fun k _ => abs_nonneg (estimate k-θ)) hin
    unfold sequentialPath
    rw [abs_mul, abs_mul, abs_of_nonneg t.2.1, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (1 : ℝ)*Real.sqrt n*cap :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)) hsum
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · intro t
    have hcont : Continuous (fun u : Time => (u : ℝ)*Real.sqrt n*
          (estimate ⌊(n : ℝ)*(t : ℝ)⌋₊-θ)) := by fun_prop
    refine (hcont.continuousAt.continuousWithinAt).congr' ?_
    filter_upwards [natFloor_clock_right n t] with u hu
    simp [sequentialPath, hu]
  · intro t
    rcases n.eq_zero_or_pos with rfl|hn
    · have hz : sequentialPath 0 θ estimate = fun _ : Time => 0 := by
        funext u
        simp [sequentialPath]
      rw [hz]
      exact ⟨0,tendsto_const_nhds⟩
    let k := (⌈(n : ℝ)*(t : ℝ)⌉-1).toNat
    have hcont : Continuous (fun u : Time => (u : ℝ)*Real.sqrt n*(estimate k-θ)) := by
      fun_prop
    refine ⟨(t : ℝ)*Real.sqrt n*(estimate k-θ),
      (hcont.continuousAt.continuousWithinAt).congr' ?_⟩
    filter_upwards [natFloor_clock_left n hn t] with u hu
    simp [sequentialPath, k, hu]

theorem continuous_isCadlag (x : Path) (hx : Continuous x) : IsCadlag x := by
  have : CompactSpace Time := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn ⟨finalTime, Set.mem_univ _⟩
    (continuous_abs.comp hx).continuousOn
  refine ⟨⟨|x t|, abs_nonneg _, fun u => ht (Set.mem_univ u)⟩, ?_, ?_⟩
  · exact fun u => hx.continuousAt.continuousWithinAt
  · exact fun u => ⟨x u,hx.continuousAt.continuousWithinAt⟩

theorem brownian_scaledPath_cadlag {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : ProbabilityTheory.IsBrownianReal B Q) (c : ℝ) :
    ∀ᵐ ω ∂Q, IsCadlag (fun t => c*B ⟨(t : ℝ),t.2.1⟩ ω) := by
  let timeToNNReal : Time → ℝ≥0 := fun t => ⟨(t : ℝ),t.2.1⟩
  have ht : Continuous timeToNNReal := continuous_subtype_val.subtype_mk _
  filter_upwards [hB.cont] with ω hω
  exact continuous_isCadlag _ (continuous_const.mul (hω.comp ht))

/-- An error vanishing in probability transfers expectations of each path test. -/
theorem pathTest_integral_difference {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → Path) (r : ℕ → Ω → ℝ)
    (F : Path → ℝ) (hF : IsPathTest F)
    (hX : ∀ n, AEMeasurable (fun ω => F (X n ω)) P)
    (hY : ∀ n, AEMeasurable (fun ω => F (Y n ω)) P)
    (herror : ∀ n, ∀ᵐ ω ∂P,
      IsCadlag (X n ω) ∧ IsCadlag (Y n ω) ∧ 0 ≤ r n ω ∧
        j1Distance (X n ω) (Y n ω) ≤ ENNReal.ofReal (r n ω))
    (hr : TendstoInMeasure P r atTop (fun _ => 0)) :
    Tendsto (fun n => (∫ ω, F (X n ω) ∂P) - ∫ ω, F (Y n ω) ∂P) atTop (𝓝 0) := by
  have hInt {W : ℕ → Ω → Path}
      (hW : ∀ n, AEMeasurable (fun ω => F (W n ω)) P) (n : ℕ) :
      Integrable (fun ω => F (W n ω)) P :=
    (integrable_const (1 : ℝ)).mono' (hW n).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hF.1 (W n ω))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hsub : TendstoInMeasure P (r ∘ ns) atTop (fun _ => 0) :=
    fun ε hε => (hr ε hε).comp hns
  obtain ⟨ms, _, hms⟩ := hsub.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hpointwise : ∀ᵐ ω ∂P,
      Tendsto (fun j => F (X (ns (ms j)) ω)-F (Y (ns (ms j)) ω)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 herror,hms] with ω hω ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) ht
    rcases hω (ns (ms j)) with ⟨hx,hy,hnonneg,hle⟩
    rw [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
      ((hF.2 _ _ hx hy).trans hle)
  have hdom : ∀ j, ∀ᵐ ω ∂P,
      ‖F (X (ns (ms j)) ω)-F (Y (ns (ms j)) ω)‖ ≤ (2 : ℝ) := by
    intro j
    apply ae_of_all
    intro ω
    calc
      ‖F (X (ns (ms j)) ω)-F (Y (ns (ms j)) ω)‖ ≤
          ‖F (X (ns (ms j)) ω)‖ + ‖F (Y (ns (ms j)) ω)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [hF.1 (X (ns (ms j)) ω),hF.1 (Y (ns (ms j)) ω)]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : Ω => (2 : ℝ))
    (fun j => ((hX (ns (ms j))).sub (hY (ns (ms j)))).aestronglyMeasurable)
    (integrable_const _) hdom hpointwise
  simpa only [Function.comp_apply, Pi.sub_apply, integral_zero,
    integral_sub (hInt hX _) (hInt hY _)] using hdct

theorem pathLawsConverge_transfer {Ω ΩB : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩB] (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure ΩB)
    (X Y : ℕ → Ω → Path) (Z : ΩB → Path) (r : ℕ → Ω → ℝ)
    (hLaw : PathLawsConverge P Q Y Z)
    (hX : ∀ F, IsPathTest F → ∀ n, AEMeasurable (fun ω => F (X n ω)) P)
    (herror : ∀ n, ∀ᵐ ω ∂P, IsCadlag (X n ω) ∧ 0 ≤ r n ω ∧
        j1Distance (X n ω) (Y n ω) ≤ ENNReal.ofReal (r n ω))
    (hr : TendstoInMeasure P r atTop (fun _ => 0)) : PathLawsConverge P Q X Z := by
  refine ⟨fun n => (herror n).mono fun ω h => h.1, hLaw.2.1, ?_⟩
  intro F hF
  obtain ⟨hY,hZ,hlim⟩ := hLaw.2.2 F hF
  refine ⟨hX F hF,hZ,?_⟩
  have h := pathTest_integral_difference P X Y r F hF (hX F hF) hY
    (fun n => by
      filter_upwards [herror n,hLaw.1 n] with ω hXω hYω
      exact ⟨hXω.1,hYω,hXω.2⟩) hr
  simpa only [sub_add_cancel,zero_add] using h.add hlim

#print axioms j1Distance_le_uniform
#print axioms finalTime_edist_le_j1Distance
#print axioms sequentialPath_cadlag
#print axioms brownian_scaledPath_cadlag
#print axioms pathTest_integral_difference
#print axioms pathLawsConverge_transfer

end OMA.S_mo_335530

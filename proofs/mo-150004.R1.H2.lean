import OMAReductions.R_mo_150004_R1

/-!
# Step H2 of reduction R1 for mo-150004

Localization of the compensated test martingales. The paths are continuous
only almost surely, so we first replace the diffusion on the null set of bad
paths by the constant path at `x₀`. Completeness of `F 0` makes this harmless
for measurability. For the modified process, exit times from closed intervals
are stopping times, and stopped continuous martingales are martingales by
optional sampling on grids. The cutoff is `v` times a smooth bump that is one
on a neighborhood of the stopping interval.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology MeasureTheory

namespace OMA.P_mo_150004_R1_H2

open OMA.S_mo_150004 (generator IsDiffusion)

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-! ## Optional sampling for continuous martingales -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean (via LTS Wiki)
private def liftTime (T : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 :=
  fun ω => T ω

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean (via LTS Wiki)
private noncomputable def cut (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (t : WithTop ℝ≥0) (R ω)).untopA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean (via LTS Wiki)
private def mesh (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

private noncomputable def up (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈t * mesh n⌉₊ : ℝ≥0) / mesh n

private lemma le_up (n : ℕ) (t : ℝ≥0) : t ≤ up n t :=
  (le_div_iff₀ (mesh_pos n)).2 (Nat.le_ceil _)

private lemma up_mono (n : ℕ) : Monotone (up n) := by
  intro a b hab
  unfold up
  gcongr

private lemma up_le_add_one (n : ℕ) (t : ℝ≥0) : up n t ≤ t + 1 := by
  apply (div_le_iff₀ (mesh_pos n)).2
  rw [add_mul, one_mul]
  have h := Nat.ceil_lt_add_one (a := t * mesh n) (zero_le)
  have hm : 1 ≤ mesh n := le_add_of_nonneg_left zero_le
  exact h.le.trans (add_le_add_right hm _)

set_option maxHeartbeats 800000 in
private lemma tendsto_up (t : ℝ≥0) : Tendsto (fun n => up n t) atTop (𝓝 t) := by
  have hm : Tendsto mesh atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact le_add_of_nonneg_right zero_le_one
  apply NNReal.tendsto_coe.1
  have hmr : Tendsto (fun n => (mesh n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 hm
  have h := (tendsto_nat_ceil_mul_div_atTop (a := (t : ℝ)) t.2).comp hmr
  have ceil_real (a : ℝ≥0) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := by
    apply le_antisymm
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil a)
    · exact Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (a : ℝ))
  simpa only [up, Function.comp_def, NNReal.coe_div, NNReal.coe_natCast, ← NNReal.coe_mul,
    ceil_real] using h

private lemma up_stopping {F : Filtration ℝ≥0 m} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (liftTime T)) (n : ℕ) :
    IsStoppingTime F (liftTime (fun ω => up n (T ω))) := by
  intro t
  let b : ℝ≥0 := (⌊t * mesh n⌋₊ : ℝ≥0) / mesh n
  have hb : b ≤ t := (div_le_iff₀ (mesh_pos n)).2 (Nat.floor_le zero_le)
  have heq : {ω | liftTime (fun ω => up n (T ω)) ω ≤ (t : WithTop ℝ≥0)} =
      {ω | liftTime T ω ≤ (b : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, liftTime, WithTop.coe_le_coe, up, b,
      div_le_iff₀ (mesh_pos n), le_div_iff₀ (mesh_pos n)]
    exact (Nat.le_floor_iff zero_le).symm.trans Nat.ceil_le
  rw [heq]
  exact F.mono hb _ (hT b)

private lemma up_countable (T : Ω → ℝ≥0) (n : ℕ) :
    (range (liftTime (fun ω => up n (T ω)))).Countable := by
  let g : ℕ → WithTop ℝ≥0 := fun k => ↑((k : ℝ≥0) / mesh n)
  apply (countable_range g).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈T ω * mesh n⌉₊, rfl⟩

private lemma up_countable' (T : Ω → ℝ≥0) (n : ℕ) :
    (range (fun ω => up n (T ω))).Countable := by
  let g : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) / mesh n
  apply (countable_range g).mono
  rintro _ ⟨ω, rfl⟩
  exact ⟨⌈T ω * mesh n⌉₊, rfl⟩

private lemma measurable_sample {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : StronglyAdapted F Z) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) :
    StronglyMeasurable[hT.measurableSpace] (fun ω => Z (T ω) ω) := by
  exact (measurable_stoppedValue (hZ.isStronglyProgressive_of_continuous hcont)
    hT).stronglyMeasurable

set_option maxHeartbeats 1000000 in
private lemma sample_from_grids {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T))
    {G : Ω → ℝ} (hG : Integrable G P)
    (hcond : ∀ n : ℕ, (fun ω => Z (up n (T ω)) ω) =ᵐ[P]
      P[G | (up_stopping hT n).measurableSpace]) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, G ω ∂P := by
  let U (n : ℕ) : Ω → ℝ := fun ω => Z (up n (T ω)) ω
  have hui : UniformIntegrable U 1 P := by
    have h := hG.uniformIntegrable_condExp
      (fun n => (up_stopping hT n).measurableSpace_le)
    exact h.ae_eq (fun n => (hcond n).symm)
  have htend : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop (𝓝 (Z (T ω) ω)) :=
    ae_of_all _ fun ω => (hcont ω).continuousAt.tendsto.comp (tendsto_up (T ω))
  have hi := hui.integrable_of_ae_tendsto htend
  refine ⟨hi, ?_⟩
  intro A hA
  have hL1 := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl (by simp) hui.1
    (memLp_one_iff_integrable.mpr hi) hui.2.1 htend
  have hL1A : Tendsto (fun n => eLpNorm (U n - (fun ω => Z (T ω) ω)) 1
      (P.restrict A)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure (U n - _) Measure.restrict_le_self)
  have hlim : Tendsto (fun n => ∫ ω in A, U n ω ∂P) atTop
      (𝓝 (∫ ω in A, Z (T ω) ω ∂P)) :=
    tendsto_integral_of_L1' _ (hi.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun n => ((hui.memLp n).integrable le_rfl).mono_measure
        Measure.restrict_le_self) hL1A
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  have hAn : MeasurableSet[(up_stopping hT n).measurableSpace] A :=
    hT.measurableSpace_mono (up_stopping hT n)
      (fun ω => WithTop.coe_le_coe.2 (le_up n (T ω))) _ hA
  rw [← setIntegral_condExp (up_stopping hT n).measurableSpace_le hG hAn]
  exact setIntegral_congr_ae ((up_stopping hT n).measurableSpace_le _ hAn)
    (by filter_upwards [hcond n] with ω hω _ using hω.symm)

private lemma sample_bounded {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, Z (b + 1) ω ∂P := by
  apply sample_from_grids hcont hT (hZ.integrable (b + 1))
  intro n
  exact hZ.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (up_stopping hT n)
    (fun ω => WithTop.coe_le_coe.2 ((up_le_add_one n _).trans (add_le_add_left (hb ω) 1)))
    (up_countable T n)

private lemma sample_closed {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {G : Ω → ℝ} (hG : Integrable G P) (hZG : ∀ u, Z u =ᵐ[P] P[G | F u])
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (liftTime T)) :
    Integrable (fun ω => Z (T ω) ω) P ∧
      ∀ (A : Set Ω), MeasurableSet[hT.measurableSpace] A →
        ∫ ω in A, Z (T ω) ω ∂P = ∫ ω in A, G ω ∂P := by
  apply sample_from_grids hcont hT hG
  intro n
  let A : Ω → ℝ≥0 := fun ω => up n (T ω)
  have hA := up_stopping hT n
  have hset : (Set.univ : Set Ω) = ⋃ u ∈ range A, {ω | A ω = u} := by
    ext ω
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨A ω, mem_range_self _, rfl⟩
  change (fun ω => Z (A ω) ω) =ᵐ[P] P[G | hA.measurableSpace]
  nth_rw 1 [← @Measure.restrict_univ Ω _ P]
  rw [hset, ae_eq_restrict_biUnion_iff _ (up_countable' T n)]
  intro u _
  have hAu : {ω | A ω = u} = {ω | liftTime A ω = (u : WithTop ℝ≥0)} := by
    ext ω
    exact WithTop.coe_eq_coe.symm
  rw [hAu]
  have hval : (fun ω => Z (A ω) ω) =ᵐ[P.restrict {ω | liftTime A ω = (u : WithTop ℝ≥0)}]
      Z u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (F.le _ _ (hA.measurableSet_eq u))]
    exact Eventually.of_forall fun ω hω => congrArg (fun v => Z v ω) (WithTop.coe_eq_coe.1 hω)
  have hZu : Z u =ᵐ[P.restrict {ω | liftTime A ω = (u : WithTop ℝ≥0)}]
      P[G | F u] := ae_restrict_of_ae (hZG u)
  refine hval.trans (hZu.trans ?_)
  refine (condExp_ae_eq_restrict_of_measurableSpace_eq_on hA.measurableSpace_le (F.le u)
    (hA.measurableSet_eq' u) fun s => ?_).symm
  rw [Set.inter_comm _ s, IsStoppingTime.measurableSet_inter_eq_iff]

private lemma sample_ordered {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {S T : Ω → ℝ≥0} (hS : IsStoppingTime F (liftTime S))
    (hT : IsStoppingTime F (liftTime T)) (hST : S ≤ T) {b : ℝ≥0}
    (hb : ∀ ω, T ω ≤ b) {A : Set Ω}
    (hA : MeasurableSet[hS.measurableSpace] A) :
    ∫ ω in A, Z (S ω) ω ∂P = ∫ ω in A, Z (T ω) ω ∂P := by
  rw [(sample_bounded hZ hcont hS (fun ω => (hST ω).trans (hb ω))).2 A hA,
    (sample_bounded hZ hcont hT hb).2 A
      (hS.measurableSpace_mono hT (fun ω => WithTop.coe_le_coe.2 (hST ω)) _ hA)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-308084.lean (via LTS Wiki)
private lemma lift_cut (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    liftTime (cut R t) = fun ω => min (R ω) (t : WithTop ℝ≥0) := by
  funext ω
  change (↑((min (t : WithTop ℝ≥0) (R ω)).untopA) : WithTop ℝ≥0) =
    min (R ω) (t : WithTop ℝ≥0)
  rw [min_comm (R ω)]
  have hfinite : min (t : WithTop ℝ≥0) (R ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  lift (min (t : WithTop ℝ≥0) (R ω)) to ℝ≥0 using hfinite with v
  rfl

private lemma cut_le (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : cut R t ω ≤ t :=
  WithTop.untopA_le (min_le_left _ _)

private lemma cut_mono (R : Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun t => cut R t ω) := by
  intro s t hst
  apply WithTop.coe_le_coe.1
  change liftTime (cut R s) ω ≤ liftTime (cut R t) ω
  rw [lift_cut, lift_cut]
  exact min_le_min_left _ (WithTop.coe_le_coe.2 hst)

private lemma cut_eq_of_le {R : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (h : (t : WithTop ℝ≥0) ≤ R ω) : cut R t ω = t := by
  unfold cut
  rw [min_eq_left h]
  rfl

/-! ## Exit times of continuous paths -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-447353.lean (via LTS Wiki)
private theorem hitting_le_iff_closed
    {Ω E : Type*} [TopologicalSpace E] {Y : ℝ≥0 → Ω → E}
    {D : Set E} (hD : IsClosed D) (hc : ∀ ω, Continuous (Y · ω))
    (ω : Ω) (t : ℝ≥0) :
    hittingAfter Y D 0 ω ≤ (t : WithTop ℝ≥0) ↔
      ∃ u ≤ t, Y u ω ∈ D := by
  classical
  refine ⟨?_, fun ⟨u, hut, hu⟩ ↦ (hittingAfter_le_of_mem (zero_le) hu).trans (by exact_mod_cast hut)⟩
  intro ht
  have hne : (hittingAfter Y D 0 ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
  have hex : ∃ u, Y u ω ∈ D := by
    by_contra! hn
    exact hne (hittingAfter_eq_top_iff.mpr fun u _ ↦ hn u)
  obtain ⟨v, hv⟩ := hex
  let A : Set ℝ≥0 := (Y · ω) ⁻¹' D
  have hA : IsClosed A := hD.preimage (hc ω)
  have hcompact (v : ℝ≥0) : IsCompact (Iic v) := by
    convert (isCompact_Icc (α := ℝ≥0) (a := 0) (b := v)) using 1
    ext u
    simp [zero_le]
  have hcap : IsCompact (A ∩ Iic v) := (hcompact v).inter_left hA
  have hmin := hcap.isLeast_sInf ⟨v, hv, show v ≤ v from le_rfl⟩
  have hall : IsLeast A (sInf (A ∩ Iic v)) := by
    refine ⟨hmin.1.1, fun u hu ↦ ?_⟩
    by_cases huv : u ≤ v
    · exact hmin.2 ⟨hu, huv⟩
    · exact hmin.1.2.trans (le_of_not_ge huv)
  have heq : hittingAfter Y D 0 ω = (sInf (A ∩ Iic v) : ℝ≥0) := by
    rw [hittingAfter_def]
    dsimp only
    rw [if_pos ⟨v, zero_le, hv⟩]
    congr 1
    have hset : {u : ℝ≥0 | 0 ≤ u ∧ Y u ω ∈ D} = A := by
      ext u
      exact and_iff_right (zero_le : 0 ≤ u)
    rw [hset, hall.csInf_eq]
  rw [heq, WithTop.coe_le_coe] at ht
  exact ⟨_, ht, hall.1⟩

private theorem hit_ge_stopping
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → ℝ} (ha : Adapted F Y) (hc : ∀ ω, Continuous (Y · ω)) (r : ℝ) :
    IsStoppingTime F (hittingAfter Y (Ici r) 0) := by
  intro t
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (Iic t)
  letI : Countable D := hD.to_subtype
  have heq : {ω | hittingAfter Y (Ici r) 0 ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ q : {q : ℚ // (q : ℝ) < r}, ⋃ u : D, {ω | (q.1 : ℝ) < Y u.1.1 ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, hitting_le_iff_closed isClosed_Ici hc]
    constructor
    · rintro ⟨v, hvt, hv⟩ q
      have ho : IsOpen ((fun u : Iic t ↦ Y u.1 ω) ⁻¹' Ioi (q.1 : ℝ)) :=
        isOpen_Ioi.preimage ((hc ω).comp continuous_subtype_val)
      obtain ⟨u, hu, huD⟩ := hd.inter_open_nonempty _ ho ⟨⟨v, hvt⟩, q.2.trans_le hv⟩
      exact ⟨⟨u, huD⟩, hu⟩
    · intro hh
      have hcompact : IsCompact (Iic t) := by
        convert (isCompact_Icc (α := ℝ≥0) (a := 0) (b := t)) using 1
        ext u
        simp [zero_le]
      obtain ⟨v, hvt, hv⟩ := hcompact.exists_isMaxOn
        ⟨0, show 0 ≤ t from zero_le⟩ (hc ω).continuousOn
      refine ⟨v, hvt, ?_⟩
      change r ≤ Y v ω
      by_contra! hvr
      obtain ⟨q, hvq, hqr⟩ := exists_rat_btwn hvr
      obtain ⟨u, hqu⟩ := hh ⟨q, hqr⟩
      exact (hvq.trans hqu).not_ge (hv u.1.2)
  rw [heq]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun u ↦
    F.mono u.1.2 _ (measurableSet_lt measurable_const (ha u.1.1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-447353.lean (via LTS Wiki)
private theorem le_threshold_before_hit {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (Y · ω)) (ω : Ω) (r : ℝ) (hstart : Y 0 ω ≤ r)
    (u : ℝ≥0) (hu : (u : WithTop ℝ≥0) ≤ hittingAfter Y (Ici r) 0 ω) :
    Y u ω ≤ r := by
  by_contra! hlt
  obtain ⟨v, hv, hev⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ u)
    (hc ω).continuousOn ⟨hstart, hlt.le⟩
  have hvu : v < u := lt_of_le_of_ne hv.2 fun he ↦ hlt.ne (he ▸ hev).symm
  have hhit : hittingAfter Y (Ici r) 0 ω ≤ (v : WithTop ℝ≥0) :=
    hittingAfter_le_of_mem hv.1 hev.ge
  exact hvu.not_ge (WithTop.coe_le_coe.mp (hu.trans hhit))

private lemma cut_le_R (R : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ((cut R t ω : ℝ≥0) : WithTop ℝ≥0) ≤ R ω := by
  have h : liftTime (cut R t) ω = min (R ω) (t : WithTop ℝ≥0) := congrFun (lift_cut R t) ω
  change liftTime (cut R t) ω ≤ R ω
  rw [h]
  exact min_le_left _ _

/-- A stopped continuous martingale is a martingale. -/
private lemma stopped_martingale {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Martingale Z F P) (hcont : ∀ ω, Continuous (fun t => Z t ω))
    {R : Ω → WithTop ℝ≥0} (hR : IsStoppingTime F R) :
    Martingale (stoppedProcess Z R) F P := by
  have hD (t : ℝ≥0) : IsStoppingTime F (liftTime (cut R t)) := by
    rw [lift_cut]
    exact hR.min_const t
  have had : StronglyAdapted F (stoppedProcess Z R) :=
    (hZ.stronglyAdapted.isStronglyProgressive_of_continuous hcont).stronglyAdapted_stoppedProcess
      hR
  have hZi (t : ℝ≥0) : Integrable (fun ω => Z (cut R t ω) ω) P :=
    (sample_bounded hZ hcont (hD t) (fun ω => cut_le R t ω)).1
  have hi (t : ℝ≥0) : Integrable (stoppedProcess Z R t) P := hZi t
  refine ⟨had, fun s t hst => EventuallyEq.symm
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
      (hi t) (fun _ _ _ => (hi s).integrableOn) ?_ (had s).aestronglyMeasurable)⟩
  intro A hA _
  let E : Set Ω := {ω | (s : WithTop ℝ≥0) < R ω}
  have hE : MeasurableSet[F s] E := hR.measurableSet_gt s
  have hAE : MeasurableSet[(hD s).measurableSpace] (A ∩ E) := by
    refine ⟨le_iSup (⇑F) s _ (hA.inter hE), fun u => ?_⟩
    by_cases hsu : s ≤ u
    · have hfull : A ∩ E ∩ {ω | liftTime (cut R s) ω ≤ (u : WithTop ℝ≥0)} = A ∩ E := by
        ext ω
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, ?_⟩
          change liftTime (cut R s) ω ≤ (u : WithTop ℝ≥0)
          rw [congrFun (lift_cut R s) ω]
          exact (min_le_right _ _).trans (WithTop.coe_le_coe.2 hsu)
      rw [hfull]
      exact F.mono hsu _ (hA.inter hE)
    · have hempty : A ∩ E ∩ {ω | liftTime (cut R s) ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
        ext ω
        constructor
        · rintro ⟨⟨_, hEω⟩, hle⟩
          change liftTime (cut R s) ω ≤ (u : WithTop ℝ≥0) at hle
          have hEω' : (s : WithTop ℝ≥0) < R ω := hEω
          rw [congrFun (lift_cut R s) ω, min_eq_right hEω'.le] at hle
          exact absurd (WithTop.coe_le_coe.1 hle) hsu
        · intro h
          exact absurd h (Set.notMem_empty ω)
      rw [hempty]
      exact @MeasurableSet.empty Ω (F u)
  have hsample := sample_ordered hZ hcont (hD s) (hD t)
    (fun ω => cut_mono R ω hst) (fun ω => cut_le R t ω) hAE
  have hsub : (fun ω => stoppedProcess Z R s ω - stoppedProcess Z R t ω) =
      E.indicator (fun ω => Z (cut R s ω) ω - Z (cut R t ω) ω) := by
    funext ω
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      rfl
    · have hs : R ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt he
      have ht := hs.trans (WithTop.coe_le_coe.2 hst)
      have hh : cut R s ω = cut R t ω := by
        unfold cut
        rw [min_eq_right hs, min_eq_right ht]
      rw [indicator_of_notMem he]
      change Z (cut R s ω) ω - Z (cut R t ω) ω = 0
      rw [hh, sub_self]
  have hzero : ∫ ω in A, (stoppedProcess Z R s ω - stoppedProcess Z R t ω) ∂P = 0 := by
    rw [hsub, setIntegral_indicator (F.le s _ hE), integral_sub (hZi s).integrableOn
      (hZi t).integrableOn, hsample, sub_self]
  rw [integral_sub (hi s).integrableOn (hi t).integrableOn, sub_eq_zero] at hzero
  exact hzero

/-! ## Modification on a null set -/

private lemma set_of_good {F : Filtration ℝ≥0 m} {μ : Measure Ω}
    (hc : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) {good : Ω → Prop}
    (hgood : ∀ᵐ ω ∂μ, good ω) {t : ℝ≥0} {s s' : Set Ω} (hs' : MeasurableSet[F t] s')
    (h : ∀ ω, good ω → (ω ∈ s ↔ ω ∈ s')) : MeasurableSet[F t] s := by
  have hB : μ {ω | ¬ good ω} = 0 := ae_iff.1 hgood
  have h0 : (0 : ℝ≥0) ≤ t := zero_le
  have hBm : MeasurableSet[F t] {ω | ¬ good ω} := F.mono h0 _ (hc _ hB)
  have hsB : MeasurableSet[F t] (s ∩ {ω | ¬ good ω}) :=
    F.mono h0 _ (hc _ (measure_mono_null inter_subset_right hB))
  have heq : s = (s' ∩ {ω | ¬ good ω}ᶜ) ∪ (s ∩ {ω | ¬ good ω}) := by
    ext ω
    by_cases hω : good ω
    · have := h ω hω
      simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hω, not_true_eq_false,
        not_false_eq_true, and_true, and_false, or_false]
      exact this
    · simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hω, not_false_eq_true,
        not_true_eq_false, and_true, and_false, false_or]
  rw [heq]
  exact (hs'.inter hBm.compl).union hsB

private lemma meas_of_good {F : Filtration ℝ≥0 m} {μ : Measure Ω}
    (hc : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) {good : Ω → Prop}
    (hgood : ∀ᵐ ω ∂μ, good ω) {t : ℝ≥0} {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    (hg : Measurable[F t] g) (h : ∀ ω, good ω → f ω = g ω) : Measurable[F t] f := by
  intro S hS
  refine set_of_good hc hgood (hg hS) fun ω hω => ?_
  simp only [mem_preimage, h ω hω]

private lemma mart_of_good {F : Filtration ℝ≥0 m} {μ : Measure Ω}
    (hc : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) {good : Ω → Prop}
    (hgood : ∀ᵐ ω ∂μ, good ω) {f g : ℝ≥0 → Ω → ℝ} (hg : Martingale g F μ)
    (h : ∀ ω, good ω → ∀ t, f t ω = g t ω) : Martingale f F μ := by
  have hfg (t : ℝ≥0) : f t =ᵐ[μ] g t := by
    filter_upwards [hgood] with ω hω using h ω hω t
  refine ⟨fun t => (meas_of_good hc hgood ((hg.1 t).measurable)
    fun ω hω => h ω hω t).stronglyMeasurable, fun i j hij => ?_⟩
  exact (condExp_congr_ae (hfg j)).trans ((hg.2 i j hij).trans (hfg i).symm)

private theorem generator_continuous {b σ φ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ)
    (hφ : ContDiff ℝ 2 φ) : Continuous (generator b σ φ) := by
  have h1 : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv φ) := by
    have h' : ContDiff ℝ (1 + 1) φ := by
      rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]
      exact hφ
    exact ((contDiff_succ_iff_deriv (n := 1)).1 h').2.2
  have h3 : Continuous (deriv (deriv φ)) := h2.continuous_deriv le_rfl
  unfold generator
  fun_prop

end OMA.P_mo_150004_R1_H2

open OMA.P_mo_150004_R1_H2 in
open OMA.S_mo_150004 (generator IsDiffusion) in
theorem OMA.solution : OMA.R_mo_150004_R1.H2 := by
  intro Ω m μ _ F _ hc b σ v x₀ X hb hσ hX hv hgen τ
  classical
  let good : Ω → Prop := fun ω => X 0 ω = x₀ ∧ Continuous (fun t => X t ω)
  have hgood : ∀ᵐ ω ∂μ, good ω := hX.2.1
  let X' : ℝ≥0 → Ω → ℝ := fun t ω => if good ω then X t ω else x₀
  have hXe : ∀ ω, good ω → ∀ t, X' t ω = X t ω := fun ω hω t => if_pos hω
  have hX'c : ∀ ω, Continuous (fun t => X' t ω) := by
    intro ω
    by_cases hω : good ω
    · simpa only [X', if_pos hω] using hω.2
    · simp only [X', if_neg hω]
      exact continuous_const
  have hX'0 : ∀ ω, X' 0 ω = x₀ := by
    intro ω
    by_cases hω : good ω
    · rw [hXe ω hω]
      exact hω.1
    · simp only [X', if_neg hω]
  have hX'ad : Adapted F X' := fun t =>
    meas_of_good hc hgood (hX.1 t) (fun ω hω => hXe ω hω t)
  let D : ℕ → Set ℝ := fun n => {x : ℝ | (n : ℝ) + 1 ≤ |x - x₀|}
  have hDc : ∀ n, IsClosed (D n) := fun n =>
    isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  let τ' : ℕ → Ω → WithTop ℝ≥0 := fun n => hittingAfter X' (D n) 0
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => |X' t ω - x₀|
  have hYc : ∀ ω, Continuous (fun t => Y t ω) := fun ω =>
    continuous_abs.comp ((hX'c ω).sub continuous_const)
  have hτY : ∀ n, τ' n = hittingAfter Y (Ici ((n : ℝ) + 1)) 0 := fun n => rfl
  have hτ'stop : ∀ n, IsStoppingTime F (τ' n) := by
    intro n
    rw [hτY n]
    exact hit_ge_stopping (fun t => continuous_abs.measurable.comp ((hX'ad t).sub_const x₀))
      hYc _
  have hτe : ∀ ω, good ω → ∀ n, τ n ω = τ' n ω := by
    intro ω hω n
    simp only [τ, τ']
    rw [hittingAfter_def, hittingAfter_def]
    simp only [hXe ω hω, D]
  have hτstop : ∀ n, IsStoppingTime F (τ n) := by
    intro n t
    refine set_of_good hc hgood (hτ'stop n t) fun ω hω => ?_
    change τ n ω ≤ (t : WithTop ℝ≥0) ↔ τ' n ω ≤ (t : WithTop ℝ≥0)
    rw [hτe ω hω n]
  have hb' : Continuous b := by
    obtain ⟨K, hK⟩ := hb
    exact hK.continuous
  have hσ' : Continuous σ := by
    obtain ⟨K, hK⟩ := hσ
    exact hK.continuous
  refine ⟨hτstop, ?_, fun n => ?_⟩
  · filter_upwards [hgood] with ω hω
    refine ⟨fun k l hkl => ?_, fun t => ?_⟩
    · change τ k ω ≤ τ l ω
      rw [hτe ω hω k, hτe ω hω l]
      cases h : τ' l ω using WithTop.recTopCoe with
      | top => exact le_top
      | coe u =>
        obtain ⟨w, hwu, hw⟩ := (hitting_le_iff_closed (hDc l) hX'c ω u).1 (le_of_eq h)
        have hw' : X' w ω ∈ D k := by
          have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
          have hw2 : (l : ℝ) + 1 ≤ |X' w ω - x₀| := hw
          change (k : ℝ) + 1 ≤ |X' w ω - x₀|
          linarith
        exact (hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ w) hw').trans
          (WithTop.coe_le_coe.2 hwu)
    · have hcompact : IsCompact (Iic t) := by
        convert (isCompact_Icc (α := ℝ≥0) (a := 0) (b := t)) using 1
        ext u
        simp [zero_le]
      obtain ⟨w, hwt, hw⟩ := hcompact.exists_isMaxOn ⟨0, show (0 : ℝ≥0) ≤ t from zero_le⟩
        (hYc ω).continuousOn
      obtain ⟨k, hk⟩ := exists_nat_gt (Y w ω)
      refine ⟨k, ?_⟩
      rw [hτe ω hω k]
      by_contra hlt
      push_neg at hlt
      obtain ⟨u, hut, hu⟩ := (hitting_le_iff_closed (hDc k) hX'c ω t).1 hlt.le
      have h1 : Y u ω ≤ Y w ω := hw hut
      have h2 : (k : ℝ) + 1 ≤ |X' u ω - x₀| := hu
      have h3 : Y u ω = |X' u ω - x₀| := rfl
      linarith
  · let χ : ContDiffBump x₀ := ⟨(n : ℝ) + 2, (n : ℝ) + 3, by positivity, by linarith⟩
    let φ : ℝ → ℝ := fun x => χ x * v x
    have hφ : ContDiff ℝ 2 φ := χ.contDiff.mul hv
    have hφs : HasCompactSupport φ := χ.hasCompactSupport.mul_right
    have hφv : ∀ x, |x - x₀| < (n : ℝ) + 2 → φ =ᶠ[𝓝 x] v := by
      intro x hx
      have hmem : x ∈ Metric.ball x₀ ((n : ℝ) + 2) := by
        rwa [Metric.mem_ball, Real.dist_eq]
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp only [φ, h1, one_mul]
    have hφv' : ∀ x, |x - x₀| ≤ (n : ℝ) + 1 → φ x = v x := fun x hx =>
      (hφv x (by linarith)).eq_of_nhds
    have hgenφ : ∀ x, |x - x₀| ≤ (n : ℝ) + 1 → generator b σ φ x ≤ 0 := by
      intro x hx
      have he := hφv x (by linarith)
      have h1 : generator b σ φ x = generator b σ v x := by
        unfold generator
        rw [he.deriv_eq, he.deriv.deriv_eq]
      rw [h1]
      exact hgen x
    have hstart : ∀ ω, Y 0 ω ≤ (n : ℝ) + 1 := by
      intro ω
      change |X' 0 ω - x₀| ≤ (n : ℝ) + 1
      rw [hX'0 ω, sub_self, abs_zero]
      positivity
    refine ⟨φ, hφ, hφs, ?_, ?_, ?_, ?_⟩
    · have hX'st : StronglyAdapted F X' := fun t => (hX'ad t).stronglyMeasurable
      have hst : StronglyAdapted F (stoppedProcess X' (τ' n)) :=
        (hX'st.isStronglyProgressive_of_continuous hX'c).stronglyAdapted_stoppedProcess
          (hτ'stop n)
      intro t
      refine meas_of_good hc hgood (hst t).measurable (fun ω hω => ?_)
      simp only [stoppedProcess, hτe ω hω n, hXe ω hω]
    · have hGc : Continuous (generator b σ φ) := generator_continuous hb' hσ' hφ
      have hM := hX.2.2 φ hφ hφs
      let M' : ℝ≥0 → Ω → ℝ := fun t ω => φ (X' t ω) - φ x₀ -
        ∫ s in (0 : ℝ)..(t : ℝ), generator b σ φ (X' s.toNNReal ω)
      have hM'c : ∀ ω, Continuous (fun t => M' t ω) := by
        intro ω
        have hf : Continuous (fun s : ℝ => generator b σ φ (X' s.toNNReal ω)) :=
          hGc.comp ((hX'c ω).comp continuous_real_toNNReal)
        have hprim : Continuous
            (fun u : ℝ => ∫ s in (0 : ℝ)..u, generator b σ φ (X' s.toNNReal ω)) :=
          intervalIntegral.continuous_primitive (fun a c => hf.intervalIntegrable a c) 0
        exact ((hφ.continuous.comp (hX'c ω)).sub continuous_const).sub
          (hprim.comp NNReal.continuous_coe)
      have hM'mart : Martingale M' F μ :=
        mart_of_good hc hgood hM (fun ω hω t => by simp only [M', hXe ω hω])
      have hst := stopped_martingale hM'mart hM'c (hτ'stop n)
      exact mart_of_good hc hgood hst
        (fun ω hω t => by simp only [stoppedProcess, M', hτe ω hω n, hXe ω hω])
    · filter_upwards [hgood] with ω hω t ht
      rw [hτe ω hω n, hτY n] at ht
      have h1 := le_threshold_before_hit hYc ω ((n : ℝ) + 1) (hstart ω) t ht
      apply hgenφ
      rw [← hXe ω hω t]
      exact h1
    · intro t
      filter_upwards [hgood] with ω hω
      have hle : ((cut (τ' n) t ω : ℝ≥0) : WithTop ℝ≥0) ≤ τ' n ω := cut_le_R (τ' n) t ω
      rw [hτY n] at hle
      have h1 := le_threshold_before_hit hYc ω ((n : ℝ) + 1) (hstart ω) _ hle
      have h2 := hφv' _ h1
      rw [hXe ω hω] at h2
      simp only [stoppedProcess, hτe ω hω n]
      exact h2

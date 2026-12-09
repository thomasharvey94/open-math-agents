import Mathlib

open Filter Set Metric MeasureTheory
open scoped Topology NNReal BigOperators

namespace OMA.S_mo_139449

abbrev Cell (N M : ℕ) := Fin N × Fin M
abbrev State (N M : ℕ) := Cell N M → ℝ

def previous {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none

def next {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

noncomputable def angleStep (M : ℕ) : ℝ := 2 / M
noncomputable def spaceStep (N : ℕ) : ℝ := 1 / N
noncomputable def angleFace (M j : ℕ) : ℝ := -1 + j * angleStep M
noncomputable def ordinate {M : ℕ} (j : Fin M) : ℝ := -1 + (j.val + (1/2 : ℝ)) * angleStep M

noncomputable def angularRate (M : ℕ) (η : ℝ) (j : ℕ) : ℝ :=
  η * (1 - angleFace M j ^ 2) / (angleStep M)^2

/-- Spatial weights use positive and negative parts separately. Angular faces
at -1 and 1 have zero conductance. -/
noncomputable def rate {N M : ℕ} (η : ℝ) (c : Cell N M) (d : Fin 4) : ℝ :=
  ![max (ordinate c.2) 0 / spaceStep N, max (-ordinate c.2) 0 / spaceStep N,
    angularRate M η c.2.val, angularRate M η (c.2.val + 1)] d

def neighbor {N M : ℕ} (c : Cell N M) (d : Fin 4) : Option (Cell N M) :=
  ![(previous c.1).map (fun i => (i, c.2)), (next c.1).map (fun i => (i, c.2)),
    (previous c.2).map (fun j => (c.1, j)), (next c.2).map (fun j => (c.1, j))] d

def neighborValue {N M : ℕ} (u : State N M) (c : Cell N M) (d : Fin 4) : ℝ :=
  ((neighbor c d).map u).getD 0

noncomputable def capacity {N M : ℕ} (η : ℝ) (c : Cell N M) : ℝ := ∑ d, rate η c d

noncomputable def diagonal {N M : ℕ} (σ η : ℝ) (c : Cell N M) : ℝ := σ + capacity η c

noncomputable def activeRate {N M : ℕ} (η : ℝ) (c : Cell N M) (d : Fin 4) : ℝ :=
  if (neighbor c d).isSome then rate η c d else 0

noncomputable def margin {N M : ℕ} (σ η : ℝ) (c : Cell N M) : ℝ :=
  diagonal σ η c - ∑ d, activeRate η c d

noncomputable def forcing {N M : ℕ} (η : ℝ) (left right : Fin M → ℝ)
    (source : State N M) (c : Cell N M) : ℝ :=
  source c + (if (neighbor c 0).isNone then rate η c 0 * left c.2 else 0) +
    (if (neighbor c 1).isNone then rate η c 1 * right c.2 else 0)

noncomputable def incoming {N M : ℕ} (η : ℝ) (u : State N M) (c : Cell N M) : ℝ :=
  ∑ d, rate η c d * neighborValue u c d

noncomputable def applySlab {N M : ℕ} (σ η : ℝ) (u : State N M) : State N M :=
  fun c => diagonal σ η c * u c - incoming η u c

noncomputable def sweep {N M : ℕ} (σ η : ℝ) (b u : State N M) : State N M :=
  fun c => (b c + incoming η u c) / diagonal σ η c

def angleDiffusion (μ : ℝ) : ℝ := 1 - μ ^ 2

noncomputable def slabEnergy (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * (f s μ)^2 / 2

noncomputable def slabMass (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (f s μ)^2

noncomputable def slabDissipation (fμ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, angleDiffusion μ * (fμ s μ)^2

/-- A smooth extension of a classical solution on the closed slab. `s`
denotes the propagation coordinate and `μ` the direction cosine. -/
structure ClassicalSlab (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  cont_s : Continuous (Function.uncurry fs)
  cont_μ : Continuous (Function.uncurry fμ)
  cont_flux : Continuous (Function.uncurry fluxμ)
  streaming : ∀ s μ, HasDerivAt (fun t => f t μ) (fs s μ) s
  angular : ∀ s μ, HasDerivAt (f s) (fμ s μ) μ
  angular_flux : ∀ s μ, HasDerivAt (fun ν => angleDiffusion ν * fμ s ν) (fluxμ s μ) μ
  equation : ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-1 : ℝ) 1,
    μ * fs s μ = η * fluxμ s μ - σ * f s μ

theorem angularRate_nonneg (M j : ℕ) (hM : 0 < M) (hj : j ≤ M) (η : ℝ) (hη : 0 ≤ η) :
    0 ≤ angularRate M η j := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
  have hlo : -1 ≤ angleFace M j := by
    dsimp [angleFace, angleStep]
    have h : 0 ≤ (j : ℝ) * (2 / M) := by positivity
    linarith
  have hhi : angleFace M j ≤ 1 := by
    unfold angleFace angleStep
    have h := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ 2 / (M : ℝ))
    rw [mul_div_cancel₀ _ hm.ne'] at h
    linarith
  unfold angularRate
  apply div_nonneg (mul_nonneg hη ?_) (sq_nonneg _)
  nlinarith [mul_nonneg (show 0 ≤ 1 - angleFace M j by linarith)
    (show 0 ≤ 1 + angleFace M j by linarith)]

theorem angularRate_endpoints (M : ℕ) (hM : 0 < M) (η : ℝ) :
    angularRate M η 0 = 0 ∧ angularRate M η M = 0 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  constructor
  · norm_num [angularRate, angleFace]
  · unfold angularRate angleFace angleStep
    rw [mul_div_cancel₀ _ hm]
    norm_num

theorem rate_nonneg {N M : ℕ} (η : ℝ) (hη : 0 ≤ η) (c : Cell N M) (d : Fin 4) :
    0 ≤ rate η c d := by
  have hM : 0 < M := Nat.zero_le _ |>.trans_lt c.2.isLt
  fin_cases d
  · exact div_nonneg (le_max_right ..) (by unfold spaceStep; positivity)
  · exact div_nonneg (le_max_right ..) (by unfold spaceStep; positivity)
  · exact angularRate_nonneg M c.2.val hM c.2.isLt.le η hη
  · exact angularRate_nonneg M (c.2.val + 1) hM (by omega) η hη

theorem diagonal_pos {N M : ℕ} (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η) (c : Cell N M) :
    0 < diagonal σ η c :=
  add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg (fun _ _ => rate_nonneg η hη c _))

theorem nonnegative_forcing {N M : ℕ} (η : ℝ) (hη : 0 ≤ η) (left right : Fin M → ℝ)
    (q : State N M) (hl : ∀ j, 0 ≤ left j) (hr : ∀ j, 0 ≤ right j) (hq : ∀ c, 0 ≤ q c) :
    ∀ c, 0 ≤ forcing η left right q c := by
  intro c
  unfold forcing
  refine add_nonneg (add_nonneg (hq c) ?_) ?_
  · split
    · exact mul_nonneg (rate_nonneg η hη c 0) (hl c.2)
    · exact le_rfl
  · split
    · exact mul_nonneg (rate_nonneg η hη c 1) (hr c.2)
    · exact le_rfl

theorem neighborValue_sub {N M : ℕ} (x y : State N M) (c : Cell N M) (d : Fin 4) :
    neighborValue (x-y) c d = neighborValue x c d - neighborValue y c d := by
  unfold neighborValue
  cases neighbor c d <;> simp

theorem neighborValue_bound {N M : ℕ} (u : State N M) (c : Cell N M) (d : Fin 4) :
    |neighborValue u c d| ≤ ‖u‖ := by
  unfold neighborValue
  cases neighbor c d with
  | none => simp
  | some j => simpa only [Option.map_some, Option.getD_some, Real.norm_eq_abs] using norm_le_pi_norm u j

theorem incoming_linear {N M : ℕ} (η : ℝ) (x y : State N M) (c : Cell N M) :
    incoming η (x-y) c = incoming η x c - incoming η y c := by
  simp only [incoming, neighborValue_sub, mul_sub, Finset.sum_sub_distrib]

theorem incoming_bound {N M : ℕ} (η : ℝ) (hη : 0 ≤ η) (u : State N M) (c : Cell N M) :
    |incoming η u c| ≤ capacity η c * ‖u‖ := by
  unfold incoming capacity
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have hR := rate_nonneg η hη c d
  rw [abs_mul, abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (neighborValue_bound u c d) hR

theorem margin_identity {N M : ℕ} (σ η : ℝ) (c : Cell N M) :
    margin σ η c = σ + ∑ d, if (neighbor c d).isNone then rate η c d else 0 := by
  unfold margin diagonal capacity
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  cases h : neighbor c d <;> simp [activeRate, h]

theorem margin_ge_absorption {N M : ℕ} (σ η : ℝ) (hη : 0 ≤ η) (c : Cell N M) :
    σ ≤ margin σ η c := by
  rw [margin_identity]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => by
    split <;> first | exact rate_nonneg η hη c d | exact le_rfl)

private theorem previous_none {n : ℕ} (i : Fin n) (h : previous i = none) : i.val = 0 := by
  unfold previous at h
  split at h <;> simp_all

private theorem next_none {n : ℕ} (i : Fin n) (h : next i = none) : i.val + 1 = n := by
  unfold next at h
  split at h
  · simp at h
  · omega

theorem margin_inflow {N M : ℕ} (σ η : ℝ) (c : Cell N M) :
    margin σ η c = σ + (if (neighbor c 0).isNone then rate η c 0 else 0) +
      (if (neighbor c 1).isNone then rate η c 1 else 0) := by
  have hM : 0 < M := Nat.zero_le _ |>.trans_lt c.2.isLt
  have hzero := angularRate_endpoints M hM η
  have h2 : (if (neighbor c 2).isNone then rate η c 2 else 0) = 0 := by
    cases hprev : previous c.2 with
    | some p => simp [neighbor, hprev]
    | none => simpa [neighbor, hprev, rate, previous_none c.2 hprev] using hzero.1
  have h3 : (if (neighbor c 3).isNone then rate η c 3 else 0) = 0 := by
    cases hnext : next c.2 with
    | some p => simp [neighbor, hnext]
    | none => simpa [neighbor, hnext, rate, next_none c.2 hnext] using hzero.2
  rw [margin_identity, Fin.sum_univ_four, h2, h3]
  ring

theorem incoming_active_bound {N M : ℕ} (η : ℝ) (hη : 0 ≤ η) (u : State N M) (c : Cell N M) :
    |incoming η u c| ≤ (∑ d, activeRate η c d) * ‖u‖ := by
  unfold incoming
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have hR := rate_nonneg η hη c d
  rw [abs_mul, abs_of_nonneg hR]
  cases h : neighbor c d with
  | none => simp [neighborValue, activeRate, h]
  | some j => simpa [activeRate, h] using mul_le_mul_of_nonneg_left (neighborValue_bound u c d) hR

theorem margin_residual {N M : ℕ} (σ η R : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η) (hR : 0 ≤ R)
    (x y : State N M)
    (hr : ∀ c, |applySlab σ η x c - applySlab σ η y c| ≤ margin σ η c * R) :
    ‖x-y‖ ≤ R := by
  let e := x-y
  let r := applySlab σ η x - applySlab σ η y
  change ‖e‖ ≤ R
  by_contra! h
  have E : 0 < ‖e‖ := hR.trans_lt h
  have ht (c : Cell N M) : |e c| < ‖e‖ := by
    have hmargin := hσ.trans_le (margin_ge_absorption σ η hη c)
    have hlt := mul_lt_mul_of_pos_left h hmargin
    have he : diagonal σ η c * e c = r c + incoming η e c := by
      simp only [e, r, applySlab, Pi.sub_apply, incoming_linear]
      ring
    have hcap := incoming_active_bound η hη e c
    have hi : diagonal σ η c * |e c| ≤ margin σ η c * R + (∑ d, activeRate η c d) * ‖e‖ := by
      rw [← abs_of_pos (diagonal_pos σ η hσ hη c), ← abs_mul, he]
      exact (abs_add_le _ _).trans (add_le_add (hr c) hcap)
    have HL : diagonal σ η c * |e c| < diagonal σ η c * ‖e‖ := by
      unfold margin at hi hlt
      nlinarith only [hi, hlt]
    exact (mul_lt_mul_iff_right₀ (diagonal_pos σ η hσ hη c)).mp HL
  exact (lt_irrefl _ : ¬ ‖e‖ < ‖e‖) ((pi_norm_lt_iff E).2 (fun c => by simpa [Real.norm_eq_abs] using ht c))

/-- A truncation defect proportional to incoming streaming capacity is absorbed
by precisely that part of the diagonal margin. -/
theorem split_residual_bound {N M : ℕ} (σ η base boundary : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (ha : 0 ≤ base) (x y : State N M)
    (h : ∀ c, |applySlab σ η x c - applySlab σ η y c| ≤ base + (margin σ η c - σ) * boundary) :
    ‖x-y‖ ≤ max (base/σ) boundary := by
  apply margin_residual σ η _ hσ hη ((div_nonneg ha hσ.le).trans (le_max_left ..)) x y
  intro c
  have hm : 0 ≤ margin σ η c - σ := sub_nonneg.mpr (margin_ge_absorption σ η hη c)
  have hleft := mul_le_mul_of_nonneg_left (le_max_left (base/σ) boundary) hσ.le
  have hright := mul_le_mul_of_nonneg_left (le_max_right (base/σ) boundary) hm
  rw [mul_div_cancel₀ _ hσ.ne'] at hleft
  exact (h c).trans (by nlinarith only [hleft, hright])

theorem sweep_nonnegative {N M : ℕ} (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (b u : State N M) (hb : ∀ c, 0 ≤ b c) (hu : ∀ c, 0 ≤ u c) :
    ∀ c, 0 ≤ sweep σ η b u c := by
  intro c
  unfold sweep incoming
  apply div_nonneg (add_nonneg (hb c) ?_) (diagonal_pos σ η hσ hη c).le
  apply Finset.sum_nonneg
  intro d _
  apply mul_nonneg (rate_nonneg η hη c d)
  unfold neighborValue
  cases neighbor c d <;> simp [hu]

theorem sweep_fixed_iff {N M : ℕ} (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (b u : State N M) : sweep σ η b u = u ↔ applySlab σ η u = b := by
  rw [funext_iff, funext_iff]
  constructor
  · intro h c
    have hh := (div_eq_iff (diagonal_pos σ η hσ hη c).ne').mp (h c)
    unfold applySlab
    linarith
  · intro h c
    apply (div_eq_iff (diagonal_pos σ η hσ hη c).ne').mpr
    have hh := h c
    unfold applySlab at hh
    linarith

theorem sweep_contraction {N M : ℕ} (σ η C : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (hbound : ∀ c : Cell N M, capacity η c ≤ C) (b : State N M) :
    ContractingWith ⟨C/(σ+C), div_nonneg hC (add_nonneg hσ.le hC)⟩ (sweep σ η b) := by
  constructor
  · change C/(σ+C) < 1
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm]
    have hc : 0 ≤ C/(σ+C) := div_nonneg hC (add_nonneg hσ.le hC)
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).2
    intro c
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hh := incoming_bound η hη (x-y) c
    have hp := diagonal_pos σ η hσ hη c
    have he : sweep σ η b x c - sweep σ η b y c = incoming η (x-y) c / diagonal σ η c := by
      unfold sweep
      rw [← sub_div, incoming_linear]
      ring
    rw [he, abs_div, abs_of_pos hp]
    apply (div_le_div_of_nonneg_right hh hp.le).trans
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold diagonal
    apply (div_le_div_iff₀ hp (by positivity)).2
    change capacity η c * (σ + C) ≤ C * (σ + capacity η c)
    nlinarith [mul_le_mul_of_nonneg_left (hbound c) hσ.le]

theorem uniform_residual {N M : ℕ} (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (x y : State N M) : ‖x-y‖ ≤ ‖applySlab σ η x - applySlab σ η y‖ / σ := by
  let e := x-y
  let r := applySlab σ η x - applySlab σ η y
  change ‖e‖ ≤ ‖r‖ / σ
  by_contra! h
  have E : 0 < ‖e‖ := (div_nonneg (norm_nonneg _) hσ.le).trans_lt h
  have hR : ‖r‖ < σ * ‖e‖ := by linarith [(div_lt_iff₀ hσ).mp h]
  have ht (c : Cell N M) : |e c| < ‖e‖ := by
    have he : diagonal σ η c * e c = r c + incoming η e c := by
      simp only [e, r, applySlab, Pi.sub_apply, incoming_linear]
      ring
    have hrc : |r c| ≤ ‖r‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r c
    have hcap := incoming_bound η hη e c
    have hi : diagonal σ η c * |e c| ≤ ‖r‖ + capacity η c * ‖e‖ := by
      rw [← abs_of_pos (diagonal_pos σ η hσ hη c), ← abs_mul, he]
      exact (abs_add_le _ _).trans (add_le_add hrc hcap)
    have HL : diagonal σ η c * |e c| < diagonal σ η c * ‖e‖ := by
      unfold diagonal at *
      nlinarith only [hi, hR]
    exact (mul_lt_mul_iff_right₀ (diagonal_pos σ η hσ hη c)).mp HL
  exact (lt_irrefl _ : ¬ ‖e‖ < ‖e‖) ((pi_norm_lt_iff E).2 (fun c => by simpa [Real.norm_eq_abs] using ht c))

theorem existence_convergence {N M : ℕ} (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (b : State N M) : ∃ u : State N M,
      applySlab σ η u = b ∧
      (∀ v, applySlab σ η v = b → v = u) ∧
      (∀ x : State N M, Tendsto (fun m => (sweep σ η b)^[m] x) atTop (𝓝 u)) ∧
      ((∀ c, 0 ≤ b c) → ∀ c, 0 ≤ u c) ∧
      (∀ x : State N M, ‖x-u‖ ≤ ‖applySlab σ η x-b‖/σ) := by
  let C : ℝ := ∑ c : Cell N M, capacity η c
  have hcap (c : Cell N M) : 0 ≤ capacity η c := Finset.sum_nonneg (fun _ _ => rate_nonneg η hη c _)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun c _ => hcap c)
  have hbd (c : Cell N M) : capacity η c ≤ C :=
    Finset.single_le_sum (fun c _ => hcap c) (Finset.mem_univ c)
  have hcon := sweep_contraction σ η C hσ hη hC hbd b
  let u := hcon.fixedPoint
  have hf : sweep σ η b u = u := hcon.fixedPoint_isFixedPt
  have hsol := (sweep_fixed_iff σ η hσ hη b u).mp hf
  have hlim (x : State N M) : Tendsto (fun m => (sweep σ η b)^[m] x) atTop (𝓝 u) :=
    hcon.tendsto_iterate_fixedPoint x
  refine ⟨_, hsol, ?_, hlim, ?_, ?_⟩
  · intro v hv
    exact hcon.fixedPoint_unique' (sweep_fixed_iff σ η hσ hη b v |>.mpr hv) hf
  · intro hb c
    have hi (m : ℕ) : ∀ j, 0 ≤ ((sweep σ η b)^[m] 0) j := by
      induction m with
      | zero => intro j; simp
      | succ m h =>
        intro j
        rw [Function.iterate_succ_apply']
        exact sweep_nonnegative σ η hσ hη b _ hb h j
    have hcoord : Tendsto (fun m => ((sweep σ η b)^[m] 0) c) atTop (𝓝 (u c)) :=
      ((continuous_apply c).continuousAt.tendsto).comp (hlim 0)
    exact ge_of_tendsto hcoord (Eventually.of_forall (fun m => hi m c))
  · intro x
    simpa only [hsol] using uniform_residual σ η hσ hη x u

theorem zero_ordinate_equation {N M : ℕ} (σ η : ℝ) (left right : Fin M → ℝ)
    (q u : State N M) (c : Cell N M) (hz : ordinate c.2 = 0)
    (h : applySlab σ η u = forcing η left right q) :
    (σ + angularRate M η c.2.val + angularRate M η (c.2.val+1)) * u c = q c +
      angularRate M η c.2.val * neighborValue u c 2 +
      angularRate M η (c.2.val+1) * neighborValue u c 3 := by
  have he := congrFun h c
  simp [applySlab, diagonal, capacity, forcing, incoming, rate, hz, Fin.sum_univ_four] at he
  linarith

theorem angleDiffusion_continuous : Continuous angleDiffusion := by
  unfold angleDiffusion
  fun_prop

private theorem angleDiffusion_nonnegative (μ : ℝ) (h : μ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ angleDiffusion μ := by
  unfold angleDiffusion
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + μ by linarith [h.1])]

private theorem slice_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)

theorem slab_energy_identity (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ)
    (H : ClassicalSlab σ η f fs fμ fluxμ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (slabEnergy f) (-(η * slabDissipation fμ s + σ * slabMass f s)) s := by
  let F (t μ : ℝ) := μ * (f t μ)^2 / 2
  let D (t μ : ℝ) := μ * (f t μ * fs t μ)
  have hD : Continuous (Function.uncurry D) := continuous_snd.mul (H.cont.mul H.cont_s)
  have hF (t : ℝ) : Continuous (F t) :=
    (continuous_id.mul ((slice_continuous H.cont t).pow 2)).div_const _
  let K := Icc (s-1) (s+1) ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hkn : K.Nonempty := ⟨(s,0), ⟨⟨by linarith, by linarith⟩, by norm_num⟩⟩
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hkn hD.norm.continuousOn
  let B := ‖D p.1 p.2‖
  have hnb : Ioo (s-1) (s+1) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hDer (μ t : ℝ) : HasDerivAt (fun x => F x μ) (D t μ) t := by
    convert (((H.streaming t μ).pow 2).const_mul μ).div_const 2 using 1 <;> try rfl
    dsimp [D]
    ring
  have hInt := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (-1 : ℝ)) (b := 1) (μ := volume) (F := F) (F' := D) (bound := fun _ => B) hnb
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) ((hF s).intervalIntegrable _ _)
    (slice_continuous hD s).aestronglyMeasurable
    (ae_of_all _ fun μ hμ t ht => by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
      exact hmax (show (t, μ) ∈ K from ⟨Ioo_subset_Icc_self ht, ⟨hμ.1.le, hμ.2⟩⟩))
    (intervalIntegrable_const) (ae_of_all _ fun μ _ t _ => hDer μ t)
  have hf := slice_continuous H.cont s
  have hfμ := slice_continuous H.cont_μ s
  have hflux := slice_continuous H.cont_flux s
  have hP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f s) (v := fun μ => angleDiffusion μ * fμ s μ) (u' := fμ s) (v' := fluxμ s)
    (a := (-1 : ℝ)) (b := 1) hf.continuousOn (angleDiffusion_continuous.mul hfμ).continuousOn
    (fun μ _ => H.angular s μ) (fun μ _ => H.angular_flux s μ)
    (hfμ.intervalIntegrable _ _) (hflux.intervalIntegrable _ _)
  have hParts : (∫ μ in (-1 : ℝ)..1, f s μ * fluxμ s μ) = -slabDissipation fμ s := by
    unfold slabDissipation
    simp [angleDiffusion] at hP ⊢
    rw [hP]
    congr 1
    apply intervalIntegral.integral_congr
    intro μ _
    ring
  have hRewrite : (∫ μ in (-1 : ℝ)..1, D s μ) =
      η * (∫ μ in (-1 : ℝ)..1, f s μ * fluxμ s μ) - σ * slabMass f s := by
    have he : (∫ μ in (-1 : ℝ)..1, D s μ) =
        ∫ μ in (-1 : ℝ)..1, η * (f s μ * fluxμ s μ) - σ * (f s μ)^2 := by
      apply intervalIntegral.integral_congr
      intro μ hμ
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
      have h := H.equation s hs μ hμ
      dsimp [D]
      linear_combination f s μ * h
    rw [he, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, slabMass]
    · exact ((hf.mul hflux).const_mul _).intervalIntegrable _ _
    · exact ((hf.pow 2).const_mul _).intervalIntegrable _ _
  rw [hParts] at hRewrite
  have hinter := hInt.2
  rw [hRewrite] at hinter
  convert hinter using 1 <;> first | rfl | ring

theorem slab_homogeneous_uniqueness (σ η : ℝ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (f fs fμ fluxμ : ℝ → ℝ → ℝ) (H : ClassicalSlab σ η f fs fμ fluxμ)
    (hl : ∀ μ ∈ Ioc (0 : ℝ) 1, f 0 μ = 0) (hr : ∀ μ ∈ Ico (-1 : ℝ) 0, f 1 μ = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-1 : ℝ) 1, f s μ = 0 := by
  have hM (s : ℝ) : 0 ≤ slabMass f s := by
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hD (s : ℝ) : 0 ≤ slabDissipation fμ s := by
    exact intervalIntegral.integral_nonneg (by norm_num) (fun μ hμ =>
      mul_nonneg (angleDiffusion_nonnegative μ hμ) (sq_nonneg _))
  have hE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := slab_energy_identity σ η f fs fμ fluxμ H s hs
  have hleft : slabEnergy f 0 ≤ 0 := by
    have hneg : 0 ≤ ∫ μ in (-1 : ℝ)..1, -(μ * (f 0 μ)^2 / 2) := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro μ hμ
      apply neg_nonneg.mpr
      by_cases h : 0 < μ
      · simp [hl μ ⟨h,hμ.2⟩]
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt h) (sq_nonneg _)) (by norm_num)
    rw [intervalIntegral.integral_neg] at hneg
    exact neg_nonneg.mp hneg
  have hright : 0 ≤ slabEnergy f 1 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro μ hμ
    by_cases h : μ < 0
    · simp [hr μ ⟨hμ.1,h⟩]
    · exact div_nonneg (mul_nonneg (le_of_not_gt h) (sq_nonneg _)) (by norm_num)
  have hAnti : AntitoneOn (slabEnergy f) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hE s hs).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun s hs => (hE s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hE s (Ioo_subset_Icc_self hs)).deriv]
      exact neg_nonpos.mpr (add_nonneg (mul_nonneg hη (hD s)) (mul_nonneg hσ.le (hM s)))
  have hZero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : slabEnergy f s = 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
    exact le_antisymm ((hAnti h0 hs hs.1).trans hleft) (hright.trans (hAnti hs h1 hs.2))
  have hInterior (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (μ : ℝ) (hμ : μ ∈ Icc (-1 : ℝ) 1) :
      f s μ = 0 := by
    have hz : HasDerivAt (slabEnergy f) 0 s := by
      apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hZero t (Ioo_subset_Icc_self ht)
    have he := (hE s (Ioo_subset_Icc_self hs)).unique hz
    have hm : slabMass f s = 0 := by
      have h := mul_nonneg hη (hD s)
      nlinarith [mul_nonneg hσ.le (hM s)]
    by_contra hf
    have hpos : 0 < slabMass f s := by
      unfold slabMass
      have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => 0) (g := fun ν => (f s ν)^2) (a := (-1 : ℝ)) (b := 1)
        (by norm_num) continuousOn_const ((slice_continuous H.cont s).pow 2).continuousOn
        (fun ν _ => sq_nonneg (f s ν)) ⟨μ, hμ, sq_pos_of_ne_zero hf⟩
      simpa using hi
    linarith
  intro s hs μ hμ
  have hclosed : IsClosed {t | f t μ = 0} :=
    isClosed_eq (H.cont.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t | f t μ = 0} := fun t ht => hInterior t ht μ hμ
  have hc := closure_minimal hsub hclosed
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hc
  exact hc hs

theorem zero_angle_compatibility (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ)
    (H : ClassicalSlab σ η f fs fμ fluxμ) (s r : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hsecond : HasDerivAt (fμ s) r 0) : η * r = σ * f s 0 := by
  have hp : HasDerivAt angleDiffusion 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - (id : ℝ → ℝ)^2) 0 0
    convert h using 1 <;> first | rfl | norm_num
  have h := (H.angular_flux s 0).unique (hp.mul hsecond)
  simp [angleDiffusion] at h
  have hh := H.equation s hs 0 (by norm_num)
  rw [h, zero_mul] at hh
  linarith

theorem constant_initial_trace_impossible (σ η : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : c ≠ 0)
    (f fs fμ fluxμ : ℝ → ℝ → ℝ) (H : ClassicalSlab σ η f fs fμ fluxμ)
    (htrace : ∀ μ ∈ Icc (-1 : ℝ) 1, f 0 μ = c) : False := by
  have hconst (μ : ℝ) (hμ : μ ∈ Ioo (-1 : ℝ) 1) : fμ 0 μ = 0 := by
    apply (H.angular 0 μ).unique
    apply (hasDerivAt_const μ c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with ν hν
    exact htrace ν (Ioo_subset_Icc_self hν)
  have hdd : HasDerivAt (fμ 0) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hconst t ht
  have hh := zero_angle_compatibility σ η f fs fμ fluxμ H 0 0 (by norm_num) hdd
  rw [htrace 0 (by norm_num), mul_zero, eq_comm] at hh
  exact hc ((mul_eq_zero.mp hh).resolve_left hσ.ne')

/-- Conservative angular diffusion and sign-appropriate upwind transport in
the closed material slab. Mixed inflow yields a convergent, order-preserving
iteration with residual certificates. The continuous energy identity gives
classical uniqueness, and the grazing direction constrains initial traces. -/
theorem main :
    (∀ (N M : ℕ) (σ η : ℝ), 0 < σ → 0 ≤ η →
      ∀ (left right : Fin M → ℝ) (q : State N M),
        let b := forcing η left right q
        ∃ u : State N M, applySlab σ η u = b ∧
          (∀ v, applySlab σ η v = b → v = u) ∧
          (∀ x : State N M, Tendsto (fun m => (sweep σ η b)^[m] x) atTop (𝓝 u)) ∧
          ((∀ j, 0 ≤ left j) → (∀ j, 0 ≤ right j) → (∀ c, 0 ≤ q c) → ∀ c, 0 ≤ u c) ∧
          (∀ x, ‖x-u‖ ≤ ‖applySlab σ η x-b‖/σ) ∧
          (∀ x R, 0 ≤ R → (∀ c, |applySlab σ η x c - b c| ≤ margin σ η c * R) → ‖x-u‖ ≤ R) ∧
          (∀ x base boundary, 0 ≤ base →
            (∀ c, |applySlab σ η x c - b c| ≤ base + (margin σ η c - σ) * boundary) →
              ‖x-u‖ ≤ max (base/σ) boundary) ∧
          (∀ c : Cell N M, σ ≤ margin σ η c ∧
            margin σ η c = σ + (if (neighbor c 0).isNone then rate η c 0 else 0) +
              (if (neighbor c 1).isNone then rate η c 1 else 0)) ∧
          (∀ c, ordinate c.2 = 0 →
            (σ + angularRate M η c.2.val + angularRate M η (c.2.val+1)) * u c = q c +
              angularRate M η c.2.val * neighborValue u c 2 +
              angularRate M η (c.2.val+1) * neighborValue u c 3)) ∧
    (∀ (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ), ClassicalSlab σ η f fs fμ fluxμ →
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (slabEnergy f) (-(η * slabDissipation fμ s + σ * slabMass f s)) s) ∧
      (∀ s r : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt (fμ s) r 0 → η * r = σ * f s 0)) ∧
    (∀ (σ η : ℝ), 0 < σ → 0 ≤ η → ∀ (f fs fμ fluxμ : ℝ → ℝ → ℝ),
      ClassicalSlab σ η f fs fμ fluxμ →
      (∀ μ ∈ Ioc (0 : ℝ) 1, f 0 μ = 0) → (∀ μ ∈ Ico (-1 : ℝ) 0, f 1 μ = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-1 : ℝ) 1, f s μ = 0) ∧
    (∀ (σ η : ℝ), 0 < σ → ∀ c : ℝ, c ≠ 0 →
      ∀ (f fs fμ fluxμ : ℝ → ℝ → ℝ), ClassicalSlab σ η f fs fμ fluxμ →
      (∀ μ ∈ Icc (-1 : ℝ) 1, f 0 μ = c) → False) := by
  refine ⟨?_, ?_, slab_homogeneous_uniqueness, constant_initial_trace_impossible⟩
  · intro N M σ η hσ hη left right q b
    obtain ⟨u, h, hunique, hiter, hpos, hres⟩ := existence_convergence σ η hσ hη b
    refine ⟨u, h, hunique, hiter, fun hl hr hq => hpos (nonnegative_forcing η hη left right q hl hr hq),
      hres, ?_, ?_, fun c => ⟨margin_ge_absorption σ η hη c, margin_inflow σ η c⟩,
      fun c hc => zero_ordinate_equation σ η left right q u c hc h⟩
    · intro x R hR hr
      apply margin_residual σ η R hσ hη hR x u
      simpa [h] using hr
    · intro x base boundary hbase hr
      apply split_residual_bound σ η base boundary hσ hη hbase x u
      simpa [h] using hr
  · intro σ η f fs fμ flux H
    exact ⟨slab_energy_identity σ η f fs fμ flux H, zero_angle_compatibility σ η f fs fμ flux H⟩

#print axioms main

end OMA.S_mo_139449

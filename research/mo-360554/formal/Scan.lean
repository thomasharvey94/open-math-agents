import Mathlib
open MeasureTheory
open scoped NNReal

/-!
Poisson counting process subinterval distribution
Source: https://mathoverflow.net/questions/360554
Credit: @jaredwilder

READING CHOICES:
- Model the finite-horizon homogeneous Poisson process by K having Poisson(rate times T)
  and conditional on K, K independent uniform arrival times in the interval [0,T].
- An arrival exactly at the left endpoint does not belong to (t,t+tau];
  an arrival at the right endpoint does. Thus the count agrees with N(t+tau)-N(t).
- Window start t ranges over all real times satisfying 0 <= t and t+tau <= T.
- n is any natural number, including zero; T and tau are strictly positive.
- The answer is an exact countable Poisson mixture of finite-dimensional
  integrals of the event of an admissible window, not a claim of elementary closed form.
-/

namespace OMA.S_mo_360554

abbrev Config : Type := (k : ℕ) × (Fin k → ℝ)

noncomputable def timeLaw (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T⁻¹) • (volume.restrict (Set.Icc 0 T))

noncomputable def sampleLaw (T : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => timeLaw T)

def window (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t + τ ≤ T ∧
    (Finset.univ.filter (fun i : Fin k => t < x i ∧ x i ≤ t + τ)).card = n

def scanEvent (T τ : ℝ) (n : ℕ) : Set Config :=
  {ω | window T τ n ω.1 ω.2}

noncomputable def weight (r : ℝ≥0) (T : ℝ) (k : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(r : ℝ) * T) * ((r : ℝ) * T) ^ k / ((Nat.factorial k : ℕ) : ℝ))

noncomputable def scanMeasure (r : ℝ≥0) (T : ℝ) : Measure Config :=
  Measure.sum (fun k : ℕ => (weight r T k) •
    (sampleLaw T k).map (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)))

/-- Both changes of membership of each labelled arrival, together with start zero. -/
def candidate {k : ℕ} (τ : ℝ) (x : Fin k → ℝ) : Option (Fin k ⊕ Fin k) → ℝ
  | none => 0
  | some (.inl i) => x i
  | some (.inr i) => x i - τ

theorem window_iff_candidate (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) :
    window T τ n k x ↔ ∃ j, let t := candidate τ x j
      0 ≤ t ∧ t + τ ≤ T ∧
        (Finset.univ.filter (fun i : Fin k => t < x i ∧ x i ≤ t + τ)).card = n := by
  classical
  constructor
  · rintro ⟨t, ht, htT, hn⟩
    let starts := Finset.univ.image (candidate τ x)
    let earlier := starts.filter (· ≤ t)
    have hzero : (0 : ℝ) ∈ earlier := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩, ht⟩
    let u := earlier.max' ⟨0, hzero⟩
    have hu : u ∈ earlier := Finset.max'_mem _ _
    obtain ⟨hus, hut⟩ := Finset.mem_filter.mp hu
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hus
    have hle (a : Option (Fin k ⊕ Fin k)) : candidate τ x a ≤ t ↔ candidate τ x a ≤ u := by
      constructor
      · intro ha
        exact Finset.le_max' _ _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ha⟩)
      · exact fun h => h.trans hut
    refine ⟨j, ?_⟩
    dsimp only
    rw [hj]
    refine ⟨Finset.le_max' _ _ hzero, by linarith, ?_⟩
    rw [← hn]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hleft : x i ≤ t ↔ x i ≤ u := hle (some (.inl i))
    have hright : x i - τ ≤ t ↔ x i - τ ≤ u := hle (some (.inr i))
    rw [← not_le, ← not_le (a := x i) (b := t), ← sub_le_iff_le_add,
      ← sub_le_iff_le_add, hleft, hright]
  · rintro ⟨j, hj⟩
    exact ⟨candidate τ x j, hj⟩

theorem measurableSet_window (T τ : ℝ) (n k : ℕ) :
    MeasurableSet {x | window T τ n k x} := by
  classical
  simp_rw [window_iff_candidate]
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  let t : (Fin k → ℝ) → ℝ := fun x => candidate τ x j
  have ht : Measurable t := by
    cases j with
    | none => exact measurable_const
    | some a =>
      cases a with
      | inl i => exact measurable_pi_apply i
      | inr i => exact (measurable_pi_apply i).sub measurable_const
  have htτ : Measurable (fun x => t x + τ) := ht.add measurable_const
  have hcount : Measurable (fun x => (Finset.univ.filter
      (fun i : Fin k => t x < x i ∧ x i ≤ t x + τ)).card) := by
    have hsum : Measurable (fun x => ∑ i : Fin k,
        if t x < x i ∧ x i ≤ t x + τ then (1 : ℕ) else 0) := by
      apply Finset.measurable_fun_sum
      intro i _
      exact Measurable.ite ((measurableSet_lt ht (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) htτ)) measurable_const measurable_const
    simpa only [Finset.sum_boole, Nat.cast_id] using hsum
  exact (measurableSet_le measurable_const ht).inter
    ((measurableSet_le htτ measurable_const).inter (measurableSet_eq_fun hcount measurable_const))

theorem measurableSet_scanEvent (T τ : ℝ) (n : ℕ) : MeasurableSet (scanEvent T τ n) :=
  MeasurableSpace.measurableSet_iInf.mpr (fun k => measurableSet_window T τ n k)

theorem main :
    ∀ (r : ℝ≥0) (T τ : ℝ) (n : ℕ), 0 < T → 0 < τ →
    scanMeasure r T (scanEvent T τ n) =
      ∑' k : ℕ, weight r T k * sampleLaw T k {x | window T τ n k x} := by
  intro r T τ n _ _
  have hs := measurableSet_scanEvent T τ n
  rw [scanMeasure, Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  have hmk : Measurable (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) :=
    fun _ h => MeasurableSpace.measurableSet_iInf.mp h k
  rw [Measure.smul_apply, Measure.map_apply hmk hs]
  rfl

end OMA.S_mo_360554

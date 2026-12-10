import OMAStatements.S_mo_140702

-- Problem: Identification of a curious function
-- Credit: @thomasharvey94

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open OMA.S_mo_140702

namespace PrefixBeta

private theorem normalizer (k m : ℕ) :
    beta ((k : ℝ)+1) ((m : ℝ)+1) =
      (((k+m+1 : ℕ) : ℝ) * ((k+m).choose k : ℝ))⁻¹ := by
  have h : ((k+m).choose k : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) =
      ((k+m).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial m k :
      (k+m).choose k * k.factorial * m.factorial = (k+m).factorial)
  rw [beta, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show ((k:ℝ)+1)+((m:ℝ)+1) = ((k+m+1:ℕ):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
  have hc : 0 < ((k+m).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+m)
  push_cast
  field_simp
  nlinarith [congrArg (fun z : ℝ => ((k : ℝ)+(m:ℝ)+1)*z) h]

/-- Integrating a Bernoulli cylinder against a uniform mixing probability. -/
theorem mass (k m : ℕ) :
    (∫⁻ p in Ioc (0:ℝ) 1, ENNReal.ofReal p ^ k * ENNReal.ofReal (1-p) ^ m) =
      (((k+m+1 : ℕ) : ℝ≥0∞) * ((k+m).choose k : ℝ≥0∞))⁻¹ := by
  let B := beta ((k:ℝ)+1) ((m:ℝ)+1)
  have hB : 0 < B := beta_pos (by positivity) (by positivity)
  have hn := lintegral_betaPDF_eq_one (α := (k:ℝ)+1) (β := (m:ℝ)+1)
    (by positivity) (by positivity)
  rw [lintegral_betaPDF] at hn
  let f := fun p : ℝ => ENNReal.ofReal (1 / B * p ^ k * (1-p) ^ m)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hone : (∫⁻ p in Ioo 0 1, f p) = 1 := by
    simpa [f,B,Real.rpow_natCast] using hn
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0:ℝ)) (b := 1))]
  calc
    _ = ∫⁻ p in Ioo (0:ℝ) 1, ENNReal.ofReal B * f p := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro p hp
      dsimp only [f]
      rw [← ENNReal.ofReal_pow hp.1.le, ← ENNReal.ofReal_pow (by linarith [hp.2] : 0 ≤ 1-p),
        ← ENNReal.ofReal_mul (pow_nonneg hp.1.le k), ← ENNReal.ofReal_mul hB.le]
      congr 1
      field_simp
    _ = ENNReal.ofReal B := by rw [lintegral_const_mul _ hf, hone, mul_one]
    _ = _ := by
      dsimp [B]
      have hc : 0 < ((k+m).choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ k+m)
      rw [normalizer, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      norm_cast

end PrefixBeta

namespace PrefixCoder

private def bit (w : ℕ → Bool) (n i : ℕ) := if i = n then false else w i

private def cell (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  if w n = true then (Finset.range (n+1) : Set ℕ).pi (fun i => {bit w n i}) else ∅

private theorem mem_cell (w v : ℕ → Bool) (n : ℕ) :
    v ∈ cell w n ↔ v n = false ∧ w n = true ∧ ∀ j < n, v j = w j := by
  classical
  by_cases hw : w n = true
  · simp only [cell, hw, if_true, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        Set.mem_singleton_iff, true_and]
    constructor
    · intro h
      exact ⟨by simpa [bit] using h n (by omega), fun j hj => by
        simpa [bit, Nat.ne_of_lt hj] using h j (by omega)⟩
    · rintro ⟨hn, h⟩ j hj
      by_cases he : j = n
      · simpa [bit, he] using hn
      · simpa [bit, he] using h j (by omega)
  · simp [cell, hw]

private theorem cell_meas (w : ℕ → Bool) (n : ℕ) : MeasurableSet (cell w n) := by
  unfold cell
  split
  · exact MeasurableSet.pi (Set.to_countable _) (fun i _ => measurableSet_singleton _)
  · exact MeasurableSet.empty

private theorem cell_disjoint (w : ℕ → Bool) : Pairwise (fun i j => Disjoint (cell w i) (cell w j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun v hi hj => ?_
  obtain ⟨vi, wi, ai⟩ := (mem_cell w v i).mp hi
  obtain ⟨vj, wj, aj⟩ := (mem_cell w v j).mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [vi, wi] using aj i h
  · simpa [vj, wj] using ai j h

private lemma massBit (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) {b} =
      if b = true then ENNReal.ofReal p else ENNReal.ofReal (1-p) := by
  rw [Set.projIcc_of_mem _ hp]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) (by simp)]
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by decide)]
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl

private noncomputable def piece (w : ℕ → Bool) (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  if w n = true then ENNReal.ofReal p ^ earlierOnes w n *
    ENNReal.ofReal (1-p) ^ (n - earlierOnes w n + 1) else 0

private theorem cell_mass (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (w : ℕ → Bool) (n : ℕ) :
    biasedDigits p (cell w n) = piece w n p := by
  classical
  by_cases h : w n = true
  · simp only [cell, h, if_true, biasedDigits, piece]
    rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _), Finset.prod_range_succ]
    simp_rw [massBit p hp]
    have hb : bit w n n = false := by simp [bit]
    simp only [hb, Bool.false_eq_true, if_false]
    have hprod : (∏ i ∈ Finset.range n, (if bit w n i = true then
           ENNReal.ofReal p else ENNReal.ofReal (1-p))) =
        ∏ i ∈ Finset.range n, (if w i = true then ENNReal.ofReal p else ENNReal.ofReal (1-p)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [bit, Nat.ne_of_lt (Finset.mem_range.mp hi)]
    rw [hprod, Finset.prod_ite]
    simp only [Finset.prod_const]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => w i = true)
    simp only [Finset.card_range] at hsum
    have hct : ((Finset.range n).filter (fun i => ¬ w i = true)).card = n - earlierOnes w n := by
      unfold earlierOnes
      omega
    rw [hct, pow_succ, ← mul_assoc]
    rfl
  · simp [cell, piece, h]

private theorem assemble (integral_mass : ∀ k m : ℕ,
    (∫⁻ p in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal p ^ k * ENNReal.ofReal (1-p) ^ m) =
      ((↑(k+m+1) : ℝ≥0∞) * ↑((k+m).choose k))⁻¹) :
    type_of% @OMA.S_mo_140702.main := by
  classical
  intro w
  have hu : lexBelow w = ⋃ n, cell w n := by
    ext v
    simp only [lexBelow, Set.mem_ofPred_eq, Set.mem_iUnion, mem_cell]
  have hm (n : ℕ) : Measurable (piece w n) := by
    unfold piece
    split <;> fun_prop
  symm
  calc
    _ = ∫⁻ p in Set.Ioc (0:ℝ) 1, ∑' n, piece w n p := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun p hp => ?_)
      rw [hu, measure_iUnion (cell_disjoint w) (cell_meas w)]
      exact tsum_congr fun n => cell_mass p ⟨hp.1.le,hp.2⟩ w n
    _ = ∑' n, ∫⁻ p in Set.Ioc (0:ℝ) 1, piece w n p :=
      lintegral_tsum (fun n => (hm n).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro n
      have hk : earlierOnes w n ≤ n := by
        exact (Finset.card_filter_le ..).trans_eq (Finset.card_range n)
      by_cases h : w n = true
      · simp only [piece, h, if_true]
        rw [integral_mass]
        simp only [show earlierOnes w n + (n-earlierOnes w n+1) = n+1 by omega]
      · simp [piece, h]

end PrefixCoder

theorem OMA.solution : type_of% @OMA.S_mo_140702.main :=
  PrefixCoder.assemble PrefixBeta.mass

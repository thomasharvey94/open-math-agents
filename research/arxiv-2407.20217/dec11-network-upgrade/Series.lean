import UpgradeDecision

namespace AllTerminalSeries

def oneFailure : List ℝ → ℝ
  | [] => 0
  | h::hs => (1-h)*hs.prod + h*oneFailure hs

def admissible (hs : List ℝ) := hs.prod + oneFailure hs
noncomputable def effective (hs : List ℝ) := hs.prod / admissible hs

/-- Arbitrary independent segment reliabilities. Each possible single break
contributes its failure-to-survival odds times the intact probability. -/
theorem single_break_odds (hs : List ℝ) (pos : ∀ h ∈ hs, 0<h) :
    oneFailure hs = hs.prod*(hs.map (fun h => (1-h)/h)).sum := by
  induction hs with
  | nil => simp [oneFailure]
  | cons h hs ih =>
    have hh := pos h (by simp)
    have ht := ih (fun a ha => pos a (by simp [ha]))
    simp only [oneFailure,List.prod_cons,List.map_cons,List.sum_cons,ht]
    field_simp

theorem effective_odds (hs : List ℝ) (pos : ∀ h∈hs, 0<h) :
    effective hs = 1/(1+(hs.map (fun h => (1-h)/h)).sum) := by
  have hp : 0 < hs.prod := List.prod_pos pos
  unfold effective admissible
  rw [single_break_odds hs pos, ← mul_one_add]
  field_simp

theorem homogeneous_break (n : ℕ) (h : ℝ) :
    oneFailure (List.replicate (n+1) h) = (n+1)*(1-h)*h^n := by
  induction n with
  | zero => simp [oneFailure,List.replicate_succ]
  | succ n ih =>
    rw [List.replicate_succ,oneFailure,ih,List.prod_replicate]
    push_cast
    ring

theorem homogeneous_admissible (n : ℕ) (h : ℝ) :
    admissible (List.replicate (n+1) h) = h^n*(h+(n+1)*(1-h)) := by
  unfold admissible
  rw [homogeneous_break,List.prod_replicate]
  ring

noncomputable def chainSurvival (L h : ℝ) := h/(h+L*(1-h))

theorem homogeneous_effective (n : ℕ) {h : ℝ} (hp : 0<h) :
    effective (List.replicate (n+1) h) = chainSurvival (n+1) h := by
  unfold effective chainSurvival
  rw [homogeneous_admissible,List.prod_replicate,pow_succ]
  rw [mul_div_mul_left _ _ (pow_ne_zero n hp.ne')]

/-- On the running event, A is precisely the set of intact chains. The unbroken
and single-break masses each factor into the admissibility mass times a Bernoulli
mass. An arbitrary collection C can encode the connected spanning subsets. -/
theorem weighted_subset_reduction {E : Type*} [Fintype E] [DecidableEq E]
    (hs : E → List ℝ) (good : ∀ e, admissible (hs e) ≠ 0) (C : Finset (Finset E)) :
    (∑ A ∈ C, ∏ e, if e ∈ A then (hs e).prod else oneFailure (hs e)) =
    (∏ e, admissible (hs e)) *
      ∑ A ∈ C, ∏ e, if e ∈ A then effective (hs e) else 1-effective (hs e) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro e _
  have he := good e
  by_cases h : e ∈ A
  · simp only [h,if_true,effective]
    field_simp
  · simp only [h,if_false,effective]
    field_simp
    unfold admissible
    ring

/-- Conditioning all chains on at most one break preserves the optimal choice
whenever the two survival parameters are common across competing designs. -/
theorem lift_best (i : UpgradeDecision.Profile) {p q g j : ℝ}
    (hg : 0≤g) (hj : 0≤j) (best : UpgradeDecision.Best i p q) :
    ∀ k, g^10 * j * UpgradeDecision.R k p q ≤ g^10 * j * UpgradeDecision.R i p q :=
  fun k => mul_le_mul_of_nonneg_left (best k) (mul_nonneg (pow_nonneg hg _) hj)

private theorem double_table {p : ℝ} (hp : 0<p) (hP : p<1) :
    let q := p/(2-p)
    (p ≤ 2/3 → UpgradeDecision.Best .p5 p q) ∧
    (2/3 ≤ p → UpgradeDecision.Best .p1 p q) := by
  have den : 0 < 2-p := by linarith
  have den₁ : 0 < 2*(2-p^2) := by
    have := mul_pos (show 0<1-p by linarith) (show 0<1+p by linarith)
    nlinarith
  have hq : 0<p/(2-p) := div_pos hp den
  have low : p/(2-p) ≤ p := by
    apply (div_le_iff₀ den).2
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hP.le)]
  have cross : p*(5-4*p)*(2-p)-p*(2*(2-p^2)) = p*(3-2*p)*(2-3*p) := by ring
  have pos : 0 ≤ p*(3-2*p) := mul_nonneg hp.le (by linarith)
  have ht : UpgradeDecision.threshold ≤ 2/3 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hr : 0<Real.sqrt 2 := by positivity
    have hle : Real.sqrt 2 ≤ 3 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    unfold UpgradeDecision.threshold
    have : (1:ℝ)/3 ≤ 1/Real.sqrt 2 := (div_le_div_iff₀ (by norm_num) hr).2 (by linarith)
    linarith
  obtain ⟨left,right⟩ := UpgradeDecision.optimal_upgrade hp hP hq (low.trans_lt hP)
  constructor
  · intro h
    rcases le_total p UpgradeDecision.threshold with hsmall | hlarge
    · exact (left hsmall).1 low
    · apply (right hlarge).1
      apply (div_le_div_iff₀ den den₁).2
      linarith only [cross,mul_nonneg pos (show 0≤2-3*p by linarith)]
  · intro h
    apply (right (ht.trans h)).2.1 _ low
    apply (div_le_div_iff₀ den₁ den).2
    linarith only [cross,mul_nonpos_of_nonneg_of_nonpos pos (show 2-3*p≤0 by linarith)]

/-- Ordinary routes with L links and one marked route with 2L links have a
single design switch at physical-link survival 2L/(1+2L). The algebra even
holds for a positive real L, in particular for all positive integer lengths. -/
theorem doubled_design {L h : ℝ} (hL : 0<L) (hh : 0<h) (hH : h<1) :
    let p := chainSurvival L h
    let q := chainSurvival (2*L) h
    (h ≤ 2*L/(1+2*L) → UpgradeDecision.Best .p5 p q) ∧
    (2*L/(1+2*L) ≤ h → UpgradeDecision.Best .p1 p q) := by
  let p := chainSurvival L h
  have gain : 0 < L*(1-h) := mul_pos hL (sub_pos.mpr hH)
  have den : 0<h+L*(1-h) := by linarith
  have den₂ : 0<h+2*L*(1-h) := by nlinarith only [gain,hh]
  have hp : 0<p := div_pos hh den
  have hP : p<1 := (div_lt_one den).2 (by linarith)
  have qeq : chainSurvival (2*L) h = p/(2-p) := by
    have htwo : 0 < 2-p := by linarith
    apply (eq_div_iff (ne_of_gt htwo)).2
    dsimp [p,chainSurvival]
    field_simp
    ring
  dsimp only
  change (_ → UpgradeDecision.Best .p5 p _) ∧ (_ → UpgradeDecision.Best .p1 p _)
  rw [qeq]
  obtain ⟨lo,hi⟩ := double_table hp hP
  have dt : 0 < 1+2*L := by positivity
  constructor
  · intro hx
    apply lo
    apply (div_le_div_iff₀ den (by norm_num : (0:ℝ)<3)).2
    nlinarith only [(le_div_iff₀ dt).1 hx]
  · intro hx
    apply hi
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<3) den).2
    nlinarith only [(div_le_iff₀ dt).1 hx]

end AllTerminalSeries

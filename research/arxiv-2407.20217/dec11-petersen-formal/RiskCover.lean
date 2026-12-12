import SpanningLinks

namespace OMA.S_arxiv_2407_20217.Risk
open Finset

/-- A scenario records exactly which events occur together. -/
abbrev Scenario (r : ℕ) := Finset (Fin r)
abbrev Weights (r : ℕ) := Scenario r → ℝ

variable {r : ℕ}

noncomputable def marginal (p : Weights r) (i : Fin r) : ℝ :=
  ∑ S, if i ∈ S then p S else 0

open Classical in
noncomputable def loss (bad : Scenario r → Prop) (p : Weights r) : ℝ :=
  ∑ S, if bad S then p S else 0

noncomputable def cost (q c : Fin r → ℝ) (b : ℝ) : ℝ :=
  b + ∑ i, c i * q i

/-- The event probabilities may be dependent. Only the individual upper
bounds are imposed. -/
structure Law (p : Weights r) (q : Fin r → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ p S
  total : (∑ S, p S) = 1
  cap : ∀ i, marginal p i ≤ q i

/-- A nonnegative base price and event prices covering every adverse outcome. -/
structure Cover (bad : Scenario r → Prop) (c : Fin r → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  base : 0 ≤ b
  covers : ∀ S, bad S → 1 ≤ b + ∑ i ∈ S, c i

/-- Mass on adverse scenarios that fits under the marginal caps. -/
structure Packing (bad : Scenario r → Prop) (w : Weights r) (q : Fin r → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  total : (∑ S, w S) ≤ 1
  cap : ∀ i, marginal w i ≤ q i
  support : ∀ S, ¬bad S → w S = 0

variable {bad : Scenario r → Prop} {p w : Weights r} {q c : Fin r → ℝ} {b : ℝ}

/-- It suffices to price a collection of witness scenarios, such as the
minimal cutsets, if every adverse scenario contains one of them. -/
theorem Cover.of_witnesses {W : Finset (Scenario r)} (nonneg : ∀ i, 0 ≤ c i)
    (base : 0 ≤ b) (witness : ∀ S, bad S → ∃ T ∈ W, T ⊆ S)
    (priced : ∀ T ∈ W, 1 ≤ b + ∑ i ∈ T, c i) : Cover bad c b where
  nonneg := nonneg
  base := base
  covers := by
    intro S h
    obtain ⟨T,ht,sub⟩ := witness S h
    exact (priced T ht).trans (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => nonneg i))

private theorem price_sum (p : Weights r) (c : Fin r → ℝ) (b : ℝ) :
    (∑ S, (b + ∑ i ∈ S, c i) * p S) =
      b * (∑ S, p S) + ∑ i, c i * marginal p i := by
  have price (S : Scenario r) :
      (∑ i ∈ S, c i) * p S = ∑ i, c i * (if i ∈ S then p S else 0) := by
    simp only [sum_mul,mul_ite,mul_zero,← sum_filter]
    simp
  simp_rw [add_mul,price]
  rw [sum_add_distrib,← mul_sum]
  congr 1
  rw [sum_comm]
  simp_rw [marginal,mul_sum]

/-- A cover bounds the adverse probability for every joint distribution
obeying the marginal caps, even when several events occur together. -/
theorem upper (hp : Law p q) (hc : Cover bad c b) : loss bad p ≤ cost q c b := by
  classical
  calc
    loss bad p ≤ ∑ S, (b + ∑ i ∈ S, c i) * p S := by
      unfold loss
      apply sum_le_sum
      intro S _
      by_cases h : bad S
      · rw [if_pos h]
        exact le_mul_of_one_le_left (hp.nonneg S) (hc.covers S h)
      · rw [if_neg h]
        exact mul_nonneg (add_nonneg hc.base (sum_nonneg fun i _ => hc.nonneg i)) (hp.nonneg S)
    _ = b * (∑ S, p S) + ∑ i, c i * marginal p i := price_sum p c b
    _ ≤ cost q c b := by
      rw [hp.total,mul_one]
      exact add_le_add le_rfl (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hp.cap i) (hc.nonneg i))

/-- Put unused mass on the scenario in which no events occur. -/
noncomputable def fill (w : Weights r) : Weights r :=
  fun S => w S + if S = ∅ then 1 - ∑ T, w T else 0

theorem marginal_fill (w : Weights r) (i : Fin r) : marginal (fill w) i = marginal w i := by
  unfold marginal
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · simp [fill,ne_empty_of_mem hi]
  · simp [hi]

theorem fill_ge (hw : Packing bad w q) (S : Scenario r) : w S ≤ fill w S := by
  unfold fill
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr hw.total
  · exact le_rfl

theorem fill_law (hw : Packing bad w q) : Law (fill w) q where
  nonneg S := (hw.nonneg S).trans (fill_ge hw S)
  total := by simp [fill,sum_add_distrib]
  cap i := by rw [marginal_fill]; exact hw.cap i

/-- Every packing supplies a feasible distribution with at least that much
adverse probability. This also holds if the empty scenario itself is bad. -/
theorem lower (hw : Packing bad w q) : (∑ S, w S) ≤ loss bad (fill w) := by
  classical
  unfold loss
  apply sum_le_sum
  intro S _
  by_cases h : bad S
  · rw [if_pos h]
    exact fill_ge hw S
  · rw [if_neg h,hw.support S h]

/-- Matching certificates establish both the worst-case probability and a
distribution attaining it. -/
theorem tight (hc : Cover bad c b) (hw : Packing bad w q)
    (matchCost : (∑ S, w S) = cost q c b) :
    ∃ p, Law p q ∧ loss bad p = cost q c b := by
  refine ⟨fill w,fill_law hw,le_antisymm (upper (fill_law hw) hc) ?_⟩
  rw [← matchCost]
  exact lower hw

end OMA.S_arxiv_2407_20217.Risk

#print axioms OMA.S_arxiv_2407_20217.Risk.Cover.of_witnesses
#print axioms OMA.S_arxiv_2407_20217.Risk.upper
#print axioms OMA.S_arxiv_2407_20217.Risk.tight

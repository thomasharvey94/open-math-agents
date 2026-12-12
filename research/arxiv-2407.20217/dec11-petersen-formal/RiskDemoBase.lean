import RiskRegret

namespace OMA.S_arxiv_2407_20217.Risk.Demo
open Finset Network

/-- Site numbers follow North, East, South, West. Link numbers follow
NE, ES, SW, WN, NS, EW in maintenance-example.json. -/
def links : MultiGraph 4 6 := ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]

/-- Common duct, road works, then one fault per link in link order. -/
def hits : Fin 8 → Finset (Fin 6) := ![{0,3},{3,2},{0},{1},{2},{3},{4},{5}]

/-- The event caps in units of one ten-thousandth. -/
def units : Fin 8 → ℕ := ![30,10,1,1,1,1,1,1]

noncomputable def caps (i : Fin 8) : ℝ := units i / (10000 : ℝ)

noncomputable def price (P : Scenario 8) (i : Fin 8) : ℝ := if i ∈ P then 1 else 0

variable {k : ℕ}

/-- Each row specifies one scenario and its mass in ten-thousandths. -/
noncomputable def table (E : Fin k → Scenario 8) (M : Fin k → ℕ) (S : Scenario 8) : ℝ :=
  ∑ j, if S = E j then M j / (10000 : ℝ) else 0

theorem table_sum (E : Fin k → Scenario 8) (M : Fin k → ℕ) :
    (∑ S, table E M S) = ((∑ j, M j : ℕ) : ℝ) / 10000 := by
  unfold table
  rw [sum_comm]
  simp [sum_div]

theorem table_marginal (E : Fin k → Scenario 8) (M : Fin k → ℕ) (i : Fin 8) :
    marginal (table E M) i =
      ((∑ j, if i ∈ E j then M j else 0 : ℕ) : ℝ) / 10000 := by
  let ind (S : Scenario 8) : ℝ := if i ∈ S then 1 else 0
  calc
    marginal (table E M) i = ∑ S, ind S * table E M S := by
      simp [ind,marginal,ite_mul]
    _ = ∑ j, ind (E j) * (M j / (10000 : ℝ)) := by
      simp only [table,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      simp
    _ = _ := by
      rw [Nat.cast_sum,sum_div]
      apply sum_congr rfl
      intro j _
      by_cases h : i ∈ E j <;> simp [ind,h]

theorem table_packing {bad : Scenario 8 → Prop} (E : Fin k → Scenario 8) (M : Fin k → ℕ)
    (adverse : ∀ j, bad (E j))
    (total : (∑ j, M j) ≤ 10000)
    (usage : ∀ i, (∑ j, if i ∈ E j then M j else 0) ≤ units i) :
    Packing bad (table E M) caps where
  nonneg S := by
    apply sum_nonneg
    intro j _
    split <;> positivity
  total := by
    rw [table_sum,div_le_iff₀ (by norm_num : (0 : ℝ) < 10000),one_mul]
    exact_mod_cast total
  cap i := by
    rw [table_marginal,caps]
    exact div_le_div_of_nonneg_right (by exact_mod_cast usage i) (by norm_num)
  support S good := by
    apply sum_eq_zero
    intro j _
    exact if_neg (fun eq : S = E j => good (eq.symm ▸ adverse j))

theorem price_cover {bad : Scenario 8 → Prop} (P : Scenario 8)
    (safe : ∀ S, S ⊆ Pᶜ → ¬ bad S) : Cover bad (price P) 0 := by
  have nn : ∀ i, 0 ≤ price P i := by
    intro i
    unfold price
    split <;> norm_num
  refine ⟨nn,le_rfl,?_⟩
  intro S h
  have witness : ∃ i ∈ S, i ∈ P := by
    by_contra! avoid
    exact safe S (fun i hi => mem_compl.mpr (avoid i hi)) h
  obtain ⟨i,hi,paid⟩ := witness
  rw [zero_add,← show price P i = 1 by simp [price,paid]]
  exact single_le_sum (fun j _ => nn j) hi

theorem price_sum (P : Scenario 8) :
    cost caps (price P) 0 = ((∑ i, if i ∈ P then units i else 0 : ℕ) : ℝ) / 10000 := by
  rw [cost,zero_add,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ P <;> simp [price,caps,h]

/-- Reduce the probabilistic optimization to a finite price set and a short
table of adverse scenarios. The numeric checks are all on natural numbers. -/
theorem certificate {bad : Scenario 8 → Prop} (P : Scenario 8) (E : Fin k → Scenario 8)
    (M : Fin k → ℕ) (target : ℕ)
    (safe : ∀ S, S ⊆ Pᶜ → ¬ bad S)
    (adverse : ∀ j, bad (E j))
    (usage : ∀ i, (∑ j, if i ∈ E j then M j else 0) ≤ units i)
    (total : (∑ j, M j) = target) (small : target ≤ 10000)
    (value : (∑ i, if i ∈ P then units i else 0) = target) :
    Cover bad (price P) 0 ∧ Packing bad (table E M) caps ∧
      (∑ S, table E M S) = cost caps (price P) 0 ∧
      cost caps (price P) 0 = target / (10000 : ℝ) := by
  refine ⟨price_cover P safe,table_packing E M adverse (total.le.trans small) usage,?_,?_⟩
  · rw [table_sum,price_sum,total,value]
  · rw [price_sum,value]

end OMA.S_arxiv_2407_20217.Risk.Demo

#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.certificate

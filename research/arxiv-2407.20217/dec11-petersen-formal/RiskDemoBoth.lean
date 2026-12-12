import RiskDemoGraph

namespace OMA.S_arxiv_2407_20217.Risk.Demo
open Finset

set_option maxHeartbeats 1200000

/-- Twice each price for the Both diagonals row. Shared hazards cost one,
perimeter faults cost one half, and the diagonals are already out of service. -/
private def halves : Fin 8 → ℕ := ![2,2,1,1,1,1,0,0]

private noncomputable def rates (i : Fin 8) : ℝ := halves i / (2 : ℝ)

/-- With less than two half-units, no shared event and at most one
perimeter fault can have occurred. -/
private theorem cheap_shape (S : Scenario 8) (low : (∑ i ∈ S, halves i) ≤ 1) :
    ∃ i, halves i ≤ 1 ∧ S ⊆ ({i,6,7} : Scenario 8) := by
  let diagonals : Scenario 8 := {6,7}
  have positive : ∀ i, i ∉ diagonals → 0 < halves i := by
    unfold diagonals
    decide +kernel
  by_cases present : ∃ i ∈ S, i ∉ diagonals
  · obtain ⟨i,hi,nd⟩ := present
    have unit := positive i nd
    have bound := single_le_sum (fun j _ => Nat.zero_le (halves j)) hi
    refine ⟨i,bound.trans low,?_⟩
    intro j hj
    by_cases same : j = i
    · exact mem_insert.mpr (.inl same)
    apply mem_insert.mpr
    right
    by_contra no
    have other := positive j no
    have sub : ({j,i} : Scenario 8) ⊆ S := insert_subset hj (singleton_subset_iff.mpr hi)
    have two := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => Nat.zero_le (halves k))
    rw [sum_insert (by simp [same]),sum_singleton] at two
    omega
  · push Not at present
    exact ⟨6,by decide,fun i hi => mem_insert_of_mem (present i hi)⟩

private theorem diagonal_cover : Cover (outage links {4,5} hits) rates 0 := by
  have safe : ∀ i : Fin 8, halves i ≤ 1 →
      ∃ v, rooted (up {4,5} hits {i,6,7}) v := by
    unfold rooted step Endpoints
    decide +kernel
  refine ⟨fun i => by unfold rates; positivity,le_rfl,?_⟩
  intro S bad
  by_contra! cheap
  simp only [zero_add,rates,← sum_div,← Nat.cast_sum] at cheap
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),one_mul] at cheap
  have low : (∑ i ∈ S, halves i) < 2 := by exact_mod_cast cheap
  obtain ⟨i,bound,sub⟩ := cheap_shape S (Nat.le_of_lt_succ low)
  obtain ⟨v,ok⟩ := safe i bound
  exact persists (Subset.refl _) sub bad (connected v ok)

private theorem diagonal_cost : cost caps rates 0 = 42 / 10000 := by
  have eq : (∑ i, halves i * units i) = 84 := by decide +kernel
  calc
    cost caps rates 0 = ((∑ i, halves i * units i : ℕ) : ℝ) / 20000 := by
      rw [cost,zero_add,Nat.cast_sum,sum_div]
      apply sum_congr rfl
      intro i _
      rw [rates,caps,Nat.cast_mul]
      ring
    _ = _ := by rw [eq]; norm_num

/-- The two shared events can each isolate one site. Two additional
single-link fault pairs attain the full worst-case risk. -/
theorem both_diagonals :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links {4,5} hits) p = x}
      (42 / 10000) := by
  have adverse : ∀ j : Fin 4, outage links {4,5} hits
      (![({0} : Scenario 8),{1},{3,4},{2,5}] j) := by
    intro j
    fin_cases j
    · apply cut {0} <;> decide +kernel
    · apply cut {3} <;> decide +kernel
    · apply cut {2} <;> decide +kernel
    · apply cut {0} <;> decide +kernel
  have hw := table_packing ![{0},{1},{3,4},{2,5}] ![30,10,1,1] adverse
    (by decide +kernel) (by decide +kernel)
  rw [← diagonal_cost]
  apply worst diagonal_cover hw
  rw [table_sum,diagonal_cost,show (∑ i : Fin 4, (![30,10,1,1] i : ℕ)) = 42 by decide +kernel]
  norm_num

end OMA.S_arxiv_2407_20217.Risk.Demo

#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.both_diagonals

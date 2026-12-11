import SmallDominance
import MinimalState

namespace OMA.S_arxiv_2407_20217.SmallDominance
open Finset

private theorem lift_connected {n m : ℕ} {G H : MultiGraph n m} {S T : Finset (Fin m)}
    (lift : ∀ i ∈ S, ∀ a b, Endpoints (G i) a b →
      a = b ∨ ∃ j ∈ T, Endpoints (H j) a b) (c : ConnectedWith G S) : ConnectedWith H T := by
  intro a b
  have path := c a b
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    rcases lift i hi _ _ ends with rfl|next
    · exact ih
    · exact ih.tail next

private theorem loop_eq {V : Type*} {e : V × V} (loop : e.1 = e.2)
    {a b : V} (h : e = (a,b) ∨ e = (b,a)) : a = b := by
  rcases h with h|h
  · simpa [h] using loop
  · simpa [h] using loop.symm

/-- Rerouting a loop as a spare copy of one link of a minimum connected state
keeps every connected labeled state and gains at least one more. The original
and improved networks have identical terminal and link budgets. -/
theorem strictly_better_of_loop {n m : ℕ} (hn : 2 ≤ n) (G : MultiGraph n m)
    (conn : ConnectedWith G univ) (j : Fin m) (loop : (G j).1 = (G j).2) :
    ∃ H : MultiGraph n m, ConnectedWith H univ ∧ better G H := by
  classical
  obtain ⟨S,hS,essential⟩ := exists_minimal_connected G conn
  have js : j∉S := by
    intro hj
    apply essential j hj
    apply lift_connected _ hS
    intro i hi a b inc
    by_cases ij : i = j
    · subst i; exact Or.inl (loop_eq loop inc)
    · exact Or.inr ⟨i,mem_erase.mpr ⟨ij,hi⟩,inc⟩
  obtain ⟨i,hi⟩ := connected_state_nonempty hn hS
  let H := Function.update G j (G i)
  have inclus (T : Finset (Fin m)) (old : ConnectedWith G T) : ConnectedWith H T := by
    apply lift_connected _ old
    intro f hf a b inc
    by_cases fj : f = j
    · subst f; exact Or.inl (loop_eq loop inc)
    · exact Or.inr ⟨f,hf,by simpa [H,fj] using inc⟩
  let T := insert j (S.erase i)
  have gain : ConnectedWith H T := by
    apply lift_connected _ hS
    intro f hf a b inc
    right
    by_cases fi : f = i
    · subst f; exact ⟨j,mem_insert_self _ _,by simpa [H] using inc⟩
    · have fj : f ≠ j := fun h => js (h ▸ hf)
      exact ⟨f,mem_insert_of_mem (mem_erase.mpr ⟨fi,hf⟩),by simpa [H,fj] using inc⟩
  have lost : ¬ConnectedWith G T := by
    intro old
    apply essential i hi
    apply lift_connected _ old
    intro f hf a b inc
    rcases mem_insert.mp hf with rfl|stays
    · exact Or.inl (loop_eq loop inc)
    · exact Or.inr ⟨f,stays,inc⟩
  exact ⟨H,inclus univ conn,better_of_state_inclusion G H inclus ⟨T,gain,lost⟩⟩

/-- The very same competitor improves all interior common survival probabilities. -/
theorem loop_reliability_improvement {n m : ℕ} (hn : 2 ≤ n) (G : MultiGraph n m)
    (conn : ConnectedWith G univ) (j : Fin m) (loop : (G j).1 = (G j).2) :
    ∃ H : MultiGraph n m, ConnectedWith H univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability H p := by
  obtain ⟨H,hH,weak,k,hk,strict⟩ := strictly_better_of_loop hn G conn j loop
  refine ⟨H,hH,fun p hp hp' => ?_⟩
  rw [ThreeSites.reliability_by_surviving_count,ThreeSites.reliability_by_surviving_count]
  apply sum_lt_sum
  · intro i hi
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast weak i (by omega)) (by positivity)
  · exact ⟨k,mem_range.mpr (by omega),mul_lt_mul_of_pos_right (by exact_mod_cast strict) (by positivity)⟩

end OMA.S_arxiv_2407_20217.SmallDominance

#print axioms OMA.S_arxiv_2407_20217.SmallDominance.strictly_better_of_loop
#print axioms OMA.S_arxiv_2407_20217.SmallDominance.loop_reliability_improvement

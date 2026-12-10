import OMAStatements.S_mo_247897
import Mathlib.Tactic

open Finset OMA.S_mo_247897

namespace TreeMetricNetwork

private def distance (i j : Fin 5) : ℕ :=
  if i = j then 0 else if i < 3 ∧ j < 3 then 3 else if 3 ≤ i ∧ 3 ≤ j then 1 else 10

private def mixedThree : Finset (Fin 5) := {0, 1, 2, 3}
private def balanced : Finset (Fin 5) := {0, 1, 3, 4}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem threeMst : mst4 distance mixedThree 16 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem balancedMst : mst4 distance balanced 14 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem shortTree : ∀ a b c x : Fin 5, distinct4 a b c x →
    ∃ (p : Fin 2) (q : Fin 3), tree4 distance a b c x p q ≤ 16 := by decide

private theorem maximalMst (s : Finset (Fin 5)) (m : ℕ) (hm : mst4 distance s m) : m ≤ 16 := by
  obtain ⟨⟨a,b,c,x,_,_,hd,hs,_⟩, hmin⟩ := hm
  obtain ⟨p,q,h⟩ := shortTree a b c x hd
  exact (hmin a b c x p q hd hs).trans h

end TreeMetricNetwork

open TreeMetricNetwork
theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  constructor
  · intro n d D K δ m hD _ hdom hK hsep htree hmin
    obtain ⟨e,p,hparent,hcost⟩ := htree
    cases n with
    | zero =>
      have hz : m = 0 := by simpa [cost] using hcost.symm
      simp [hz]
    | succ n =>
      constructor
      · rw [← hcost]
        simp only [cost, Fin.sum_univ_succ, Fin.val_zero, if_true, Fin.val_succ,
          Nat.add_one_ne_zero, if_false, zero_add, Nat.add_one_sub_one]
        calc
          (n : ℝ) * δ = ∑ _ : Fin n, δ := by simp
          _ ≤ _ := sum_le_sum fun i _ => hsep _ _ (fun he => by
            have h := e.injective he
            have hp := hparent i.succ (by simp)
            exact (ne_of_lt hp) h.symm)
      · let root : Fin (n+1) → Fin (n+1) := fun _ => 0
        have hroot : ∀ i : Fin (n+1), i.val ≠ 0 → root i < i := fun i hi =>
          show 0 < i.val from Nat.pos_of_ne_zero hi
        apply (hmin (Equiv.refl _) root hroot).trans
        simp only [cost, Equiv.refl_apply, root, Finset.mul_sum]
        apply sum_le_sum
        intro i _
        split_ifs with hi
        · exact sum_nonneg fun j _ => mul_nonneg hK (hD i j)
        · apply (hdom i 0).trans
          apply single_le_sum (fun j _ => mul_nonneg hK (hD i j))
          exact mem_filter.mpr ⟨mem_univ _, hroot i hi⟩
  · refine ⟨distance, ?_, ?_, mixedThree, balanced, 16, 14, threeMst, balancedMst,
      by decide, maximalMst, 0, 1, 2, 3, 0, 3, 1, 4, ?_⟩
    · decide
    · decide
    · decide
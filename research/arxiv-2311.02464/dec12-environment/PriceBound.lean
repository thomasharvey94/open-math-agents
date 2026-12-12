import Mathlib

/-! Lower certificate for any finite multicover. Price and weight units can
be chosen by clearing a common denominator. A single offer can be bought
at most once. The rebate is charged even for offers that are left out. -/

namespace Transect.Pricing
open Finset

theorem dual_bound {X J : Type*} [Fintype X] [Fintype J]
    (hit : X → J → Prop) [∀ x, DecidablePred (hit x)]
    (chosen : Finset J) (demand : ℕ) (weight : X → ℕ) (fee rebate : J → ℕ)
    (covers : ∀ x, demand ≤ (chosen.filter (hit x)).card)
    (adjusted : ∀ j, (∑ x, if hit x j then weight x else 0) ≤ fee j + rebate j) :
    demand * ∑ x, weight x ≤ (∑ j ∈ chosen, fee j) + ∑ j, rebate j := by
  calc
    _ = ∑ x, demand * weight x := Finset.mul_sum _ _ _
    _ ≤ ∑ x, ∑ j ∈ chosen, if hit x j then weight x else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (covers x)
    _ = ∑ j ∈ chosen, ∑ x, if hit x j then weight x else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ chosen, (fee j + rebate j) := Finset.sum_le_sum fun j _ => adjusted j
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _

#print axioms dual_bound
end Transect.Pricing

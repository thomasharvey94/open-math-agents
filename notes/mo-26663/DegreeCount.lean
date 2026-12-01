import Mathlib

/-! Finite counting estimates for the uniform tetrahedralization problem of momeara,
MathOverflow 26663. The geometric existence theorem used in the accompanying
note is due to Nevo, Santos and Wilson. -/

namespace TetrahedronSample
open Finset

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- C is any finite universe of possible cells. A member of F is identified by its cells. -/
theorem smallCount (F : Finset (Finset C)) (k : ℕ) :
    (F.filter (fun s => s.card < k)).card ≤ ∑ j ∈ range k, (Fintype.card C).choose j := by
  classical
  have incl : F.filter (fun s => s.card < k) ⊆ (range k).biUnion (fun j => univ.powersetCard j) := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (mem_filter.mp hs).2,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ j ∈ range k, ((univ : Finset C).powersetCard j).card := card_biUnion_le
    _ = _ := by simp [card_powersetCard]

theorem totalAtLeast (F : Finset (Finset C)) (k : ℕ) :
    k * (F.card - ∑ j ∈ range k, (Fintype.card C).choose j) ≤ ∑ s ∈ F, s.card := by
  classical
  have h := smallCount F k
  have part := card_filter_add_card_filter_not (s:=F) (fun s => s.card < k)
  let big := F.filter (fun s => ¬s.card < k)
  have bigcard : F.card - ∑ j ∈ range k, (Fintype.card C).choose j ≤ big.card := by
    dsimp [big]
    omega
  calc
    _ ≤ k * big.card := Nat.mul_le_mul_left _ bigcard
    _ = ∑ _ ∈ big,k := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ big,s.card := sum_le_sum fun s hs => Nat.le_of_not_lt (mem_filter.mp hs).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

omit [Fintype C] [DecidableEq C] in
theorem incidenceTotal (points : C → Finset V) (four : ∀ c, (points c).card = 4)
    (F : Finset (Finset C)) :
    (∑ s ∈ F, ∑ v : V, (s.filter (fun c => v ∈ points c)).card) = 4 * ∑ s ∈ F,s.card := by
  classical
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  calc
    _ = ∑ v : V, ∑ c ∈ s, (if v ∈ points c then 1 else 0 : ℕ) := by simp
    _ = ∑ c ∈ s,∑ v : V,(if v ∈ points c then 1 else 0 : ℕ) := sum_comm
    _ = _ := by simp [four,Nat.mul_comm]

end TetrahedronSample
#print axioms TetrahedronSample.smallCount
#print axioms TetrahedronSample.totalAtLeast
#print axioms TetrahedronSample.incidenceTotal


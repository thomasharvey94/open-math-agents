import SensorMargin

namespace SensorMargin
open Finset
noncomputable section
open scoped Classical
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Accepts (S : Finset I) (ε : I → ℝ) (q : ℕ) (a z : I → E) :=
  ∃ bad : Finset I, bad.card ≤ q ∧ Fits (S \ bad) ε a z

/-- The contaminated readings need not occupy the same positions in the
two explanations. The strict inequality cannot be weakened. -/
theorem faults (S : Finset I) (ε : I → ℝ) (ok : ∀ i, 0 ≤ ε i)
    (a b : I → E) (q : ℕ) :
    (¬ ∃ z, Accepts S ε q a z ∧ Accepts S ε q b z) ↔
      2*q < (strong S ε a b).card := by
  constructor
  · intro distinguish
    by_contra! few
    let T := strong S ε a b
    obtain ⟨u,sub,count⟩ := exists_subset_card_eq (min_le_right q T.card)
    let v := T \ u
    have size : v.card ≤ q := by
      rw [show v = T \ u from rfl,card_sdiff_of_subset sub,count]
      change T.card ≤ 2*q at few
      omega
    have close : ∀ i ∈ S \ T, ‖a i - b i‖ ≤ 2 * ε i := by
      intro i hi
      obtain ⟨inside,out⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun big => out (mem_filter.mpr ⟨inside,big⟩)
    obtain ⟨w,ha,hb⟩ := (ambiguity _ _ _ _).mpr close
    apply distinguish
    let z := fun i => if i ∈ u then b i else if i ∈ T then a i else w i
    refine ⟨z,⟨u,by omega,?_⟩,⟨v,size,?_⟩⟩
    · intro i hi
      obtain ⟨inside,out⟩ := mem_sdiff.mp hi
      by_cases h : i ∈ T
      · simpa [z,out,h] using ok i
      · simpa [z,out,h] using ha i (mem_sdiff.mpr ⟨inside,h⟩)
    · intro i hi
      obtain ⟨inside,out⟩ := mem_sdiff.mp hi
      by_cases h : i ∈ u
      · simpa [z,h] using ok i
      · have ht : i ∉ T := fun ht => out (mem_sdiff.mpr ⟨ht,h⟩)
        simpa [z,h,ht] using hb i (mem_sdiff.mpr ⟨inside,ht⟩)
  · rintro enough ⟨z,⟨u,hu,fitA⟩,⟨v,hv,fitB⟩⟩
    have bound : (u ∪ v).card ≤ 2*q := by
      have h := card_union_le u v
      omega
    apply (erasure_test S ε a b (2*q)).mpr enough (u ∪ v) bound
    refine ⟨z,?_,?_⟩
    · intro i hi
      obtain ⟨mem,no⟩ := mem_sdiff.mp hi
      exact fitA i (mem_sdiff.mpr ⟨mem,fun h => no (mem_union.mpr (.inl h))⟩)
    · intro i hi
      obtain ⟨mem,no⟩ := mem_sdiff.mp hi
      exact fitB i (mem_sdiff.mpr ⟨mem,fun h => no (mem_union.mpr (.inr h))⟩)

end
end SensorMargin
#print axioms SensorMargin.faults

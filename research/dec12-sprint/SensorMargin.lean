import Mathlib

/-! A detector can lose a set of readings and have bounded deterministic
errors on each remaining reading. The norms and tolerances may be chosen
in the physical units of the acquisition. -/
namespace SensorMargin
open Finset
noncomputable section
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Fits (active : Finset I) (ε : I → ℝ) (a z : I → E) :=
  ∀ i ∈ active, ‖a i - z i‖ ≤ ε i

theorem ambiguity (active : Finset I) (ε : I → ℝ) (a b : I → E) :
    (∃ z, Fits active ε a z ∧ Fits active ε b z) ↔
      ∀ i ∈ active, ‖a i - b i‖ ≤ 2 * ε i := by
  constructor
  · rintro ⟨z,h,k⟩ i hi
    calc
      ‖a i - b i‖ ≤ ‖a i - z i‖ + ‖z i - b i‖ := by simpa only [sub_add_sub_cancel] using norm_add_le (a i - z i) (z i - b i)
      _ ≤ 2 * ε i := by rw [norm_sub_rev (z i)]; linarith [h i hi,k i hi]
  · intro h
    let z := fun i => (1/2 : ℝ) • (a i + b i)
    refine ⟨z,?_,?_⟩
    · intro i hi
      have e : a i - z i = (1/2 : ℝ) • (a i - b i) := by unfold z; module
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith [h i hi]
    · intro i hi
      have e : b i - z i = (1/2 : ℝ) • (b i - a i) := by unfold z; module
      rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),norm_sub_rev]
      linarith [h i hi]

open scoped Classical in
def strong (S : Finset I) (ε : I → ℝ) (a b : I → E) :=
  S.filter fun i => 2 * ε i < ‖a i - b i‖

open scoped Classical in
theorem erasure_test (S : Finset I) (ε : I → ℝ) (a b : I → E) (q : ℕ) :
    (∀ lost : Finset I, lost.card ≤ q →
      ¬ ∃ z, Fits (S \ lost) ε a z ∧ Fits (S \ lost) ε b z) ↔
      q < (strong S ε a b).card := by
  constructor
  · intro safe
    by_contra! small
    apply safe (strong S ε a b) small
    apply (ambiguity _ _ _ _).mpr
    intro i hi
    obtain ⟨ins,out⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => out (mem_filter.mpr ⟨ins,h⟩)
  · intro enough lost bound same
    have close := (ambiguity _ _ _ _).mp same
    have sub : strong S ε a b ⊆ lost := by
      intro i hi
      obtain ⟨ins,big⟩ := mem_filter.mp hi
      by_contra outside
      exact big.not_ge (close i (mem_sdiff.mpr ⟨ins,outside⟩))
    exact enough.not_ge ((card_le_card sub).trans bound)

end
end SensorMargin
#print axioms SensorMargin.ambiguity
#print axioms SensorMargin.erasure_test


import SurveyInputs
import Change

/-! Critical time-variation bound for the seven-reading survey.
The readings are separated by half an hour. The final reading is one
hour before the target time. Each original cap may increase with age. -/
namespace Transect.Timed
open Transect.Demo Transect.Survey

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

def elapsed : Fin 8 → ℤ := ![0,8,7,6,5,4,3,2]
def V (i : Fin 8) := 12 * U i + elapsed i
noncomputable def age (i : Fin 8) : ℝ := (elapsed i : ℝ)/2

noncomputable def adjusted : Survey (Fin 8) := { q with
  cap := fun i => (V i : ℝ) / 24
  cap_nonneg := by
    have hh : ∀ i, 0 ≤ V i := by decide
    intro i
    exact div_nonneg (by exact_mod_cast hh i) (by norm_num) }

theorem age_bound {i : Fin 8} (hi : i ≠ 0) : 1 ≤ age i := by
  have h : ∀ i, i ≠ 0 → 2 ≤ elapsed i := by decide
  have h' : (2 : ℝ) ≤ elapsed i := by exact_mod_cast h i hi
  unfold age
  linarith

theorem cap_eq (i : Fin 8) : adjusted.cap i = q.cap i + (1/12)*age i := by
  simp only [adjusted,V,q,age,Int.cast_add,Int.cast_mul]
  norm_num
  ring

theorem barriers : ∀ k a,
    adjusted.Barrier (initial k) 6 (pairs k a).1 (pairs k a).2 := by
  have z : ∀ k a,
      let i := (pairs k a).1
      let j := (pairs k a).2
      i ≠ 0 ∧ j ≠ 0 ∧
      ((i = j ∧ ((i.val < k.val ∧ 2*(V i + 288 + 12*D i 0) ≤ 288) ∨
        (¬i.val < k.val ∧ 2*(V i + 12*D 0 i) ≤ 288))) ∨
        (i.val < k.val ∧ ¬j.val < k.val ∧ V i + V j + 12*D i j ≤ 288)) := by decide
  intro k a
  generalize hi : (pairs k a).1 = i
  generalize hj : (pairs k a).2 = j
  have h := z k a
  dsimp only at h
  rw [hi,hj] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨he, (⟨hl, hh⟩ | ⟨hr, hh⟩)⟩ | ⟨hl, hr, hh⟩
  · refine Or.inl ⟨he, Or.inl ⟨hl, ?_⟩⟩
    have hz : 2*((V i : ℝ) + 288 + 12*(D i 0 : ℝ)) ≤ 288 := by exact_mod_cast hh
    dsimp only [adjusted, q]
    linarith
  · refine Or.inl ⟨he, Or.inr ⟨hr, ?_⟩⟩
    have hz : 2*((V i : ℝ) + 12*(D 0 i : ℝ)) ≤ 288 := by exact_mod_cast hh
    dsimp only [adjusted, q]
    linarith
  · refine Or.inr ⟨hl, hr, ?_⟩
    have hz : (V i : ℝ) + (V j : ℝ) + 12*(D i j : ℝ) ≤ 288 := by exact_mod_cast hh
    dsimp only [adjusted, q]
    linarith

theorem fit : adjusted.Fits {3} (initial 4) 6 := by
  refine ⟨?_, ?_, ?_⟩
  · have z : ∀ i : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) → i.val < 4 →
        288 ≤ 2*(V i + 288 + 12*D i 0) := by decide
    intro i hi hl
    have hz : 288 ≤ 2*((V i : ℝ) + 288 + 12*(D i 0 : ℝ)) := by
      exact_mod_cast z i hi.1 hi.2 hl
    dsimp only [adjusted, q]
    linarith
  · have z : ∀ i : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) → ¬i.val < 4 →
        288 ≤ 2*(V i + 12*D 0 i) := by decide
    intro i hi hr
    have hz : 288 ≤ 2*((V i : ℝ) + 12*(D 0 i : ℝ)) := by
      exact_mod_cast z i hi.1 hi.2 hr
    dsimp only [adjusted, q]
    linarith
  · have z : ∀ i j : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) →
        j ≠ 0 → j ∉ ({3} : Finset (Fin 8)) → i.val < 4 → ¬j.val < 4 →
        288 ≤ V i + V j + 12*D i j := by decide
    intro i j hi hj hl hr
    have hz : 288 ≤ (V i : ℝ) + (V j : ℝ) + 12*(D i j : ℝ) := by
      exact_mod_cast z i j hi.1 hi.2 hj.1 hj.2 hl hr
    dsimp only [adjusted, q]
    linarith

/-- The largest peak still compatible with one faulty reading at the critical rate is exactly 6. -/
theorem result : IsGreatest
    {t | ∃ b : Finset (Fin 8), b.card ≤ 1 ∧ adjusted.Possible b t} 6 := by
  exact adjusted.exact_peak seq pairs barriers (by decide) (by decide) fit

#print axioms result
end Transect.Timed

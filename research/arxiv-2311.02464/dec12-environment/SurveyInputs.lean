import SurveyDemo

/-!
Check that the distance matrix in the seven-reading example describes
exactly the original location windows and consecutive step bounds.
-/

namespace Transect.Demo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def Raw (p : Fin 8 → ℝ) : Prop :=
  p 0 = 0 ∧ p 1 = 0 ∧ p 7 = 12 ∧
  1 ≤ p 2 ∧ p 2 ≤ 3 ∧ 3 ≤ p 3 ∧ p 3 ≤ 5 ∧ 5 ≤ p 4 ∧ p 4 ≤ 7 ∧
  7 ≤ p 5 ∧ p 5 ≤ 9 ∧ 9 ≤ p 6 ∧ p 6 ≤ 11 ∧
  3/2 ≤ p 2 - p 1 ∧ p 2 - p 1 ≤ 5/2 ∧ 3/2 ≤ p 3 - p 2 ∧ p 3 - p 2 ≤ 5/2 ∧
  3/2 ≤ p 4 - p 3 ∧ p 4 - p 3 ≤ 5/2 ∧ 3/2 ≤ p 5 - p 4 ∧ p 5 - p 4 ≤ 5/2 ∧
  3/2 ≤ p 6 - p 5 ∧ p 6 - p 5 ≤ 5/2 ∧ 3/2 ≤ p 7 - p 6 ∧ p 7 - p 6 ≤ 5/2

theorem path_iff_raw (p : Fin 8 → ℝ) : q.Path p ↔ Raw p := by
  constructor
  · rintro ⟨h₀, h⟩
    change p 0 = 0 at h₀
    have h01 : p 1 - p 0 ≤ (0 : ℤ) / (2 : ℝ) := h 0 1
    have h10 : p 0 - p 1 ≤ (0 : ℤ) / (2 : ℝ) := h 1 0
    have h07 : p 7 - p 0 ≤ (24 : ℤ) / (2 : ℝ) := h 0 7
    have h70 : p 0 - p 7 ≤ (-24 : ℤ) / (2 : ℝ) := h 7 0
    have h03 : p 3 - p 0 ≤ (10 : ℤ) / (2 : ℝ) := h 0 3
    have h30 : p 0 - p 3 ≤ (-6 : ℤ) / (2 : ℝ) := h 3 0
    have h04 : p 4 - p 0 ≤ (14 : ℤ) / (2 : ℝ) := h 0 4
    have h40 : p 0 - p 4 ≤ (-10 : ℤ) / (2 : ℝ) := h 4 0
    have h05 : p 5 - p 0 ≤ (18 : ℤ) / (2 : ℝ) := h 0 5
    have h50 : p 0 - p 5 ≤ (-14 : ℤ) / (2 : ℝ) := h 5 0
    have h12 : p 2 - p 1 ≤ (5 : ℤ) / (2 : ℝ) := h 1 2
    have h21 : p 1 - p 2 ≤ (-3 : ℤ) / (2 : ℝ) := h 2 1
    have h23 : p 3 - p 2 ≤ (5 : ℤ) / (2 : ℝ) := h 2 3
    have h32 : p 2 - p 3 ≤ (-3 : ℤ) / (2 : ℝ) := h 3 2
    have h34 : p 4 - p 3 ≤ (5 : ℤ) / (2 : ℝ) := h 3 4
    have h43 : p 3 - p 4 ≤ (-3 : ℤ) / (2 : ℝ) := h 4 3
    have h45 : p 5 - p 4 ≤ (5 : ℤ) / (2 : ℝ) := h 4 5
    have h54 : p 4 - p 5 ≤ (-3 : ℤ) / (2 : ℝ) := h 5 4
    have h56 : p 6 - p 5 ≤ (5 : ℤ) / (2 : ℝ) := h 5 6
    have h65 : p 5 - p 6 ≤ (-3 : ℤ) / (2 : ℝ) := h 6 5
    have h67 : p 7 - p 6 ≤ (5 : ℤ) / (2 : ℝ) := h 6 7
    have h76 : p 6 - p 7 ≤ (-3 : ℤ) / (2 : ℝ) := h 7 6
    norm_num at *
    unfold Raw
    repeat' first | constructor | linarith
  · intro h
    obtain ⟨h0,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,
      h21,h12,h32,h23,h43,h34,h54,h45,h65,h56,h76,h67⟩ := h
    refine ⟨h0, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [q, D] <;> linarith!

#print axioms path_iff_raw

end Transect.Demo

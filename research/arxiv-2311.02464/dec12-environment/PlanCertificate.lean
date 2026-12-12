import SurveyPlanDemo

/-!
Complete upper and lower certificates for the synthetic resurvey decision.
-/

namespace Transect.Plan

set_option maxHeartbeats 1200000

noncomputable def position (a b c d e : ℝ) (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => a
  | 3 => b
  | 4 => c
  | 5 => d
  | 6 => e
  | _ => 12

theorem peak_left {stops : Set ℝ} (h : ∀ z ∈ stops, 15/2 ≤ z) :
    25/4 ∈ Heights stops := by
  apply witness (position 1 3 7 9 9) (17/4) 3
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · intro z hz
    linarith [h z hz, neg_le_abs (17/4-z)]

theorem peak_right {stops : Set ℝ} (h : ∀ z ∈ stops, z ≤ 9/2) :
    25/4 ∈ Heights stops := by
  apply witness (position 3 3 5 9 11) (31/4) 5
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · intro z hz
    linarith [h z hz, le_abs_self (31/4-z)]

theorem at_zero {stops : Set ℝ} (h : ∀ z ∈ stops, 3 ≤ z) :
    6 ∈ Heights stops := by
  apply witness (position 3 3 5 9 9) 0 1
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · intro z hz
    linarith [h z hz, neg_le_abs (0-z)]

theorem at_six {stops : Set ℝ} (h : ∀ z ∈ stops, z ≤ 3 ∨ 9 ≤ z) :
    6 ∈ Heights stops := by
  apply witness (position 3 3 5 9 9) 6 4
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · intro z hz
    rcases h z hz with hl|hr
    · linarith [le_abs_self (6-z)]
    · linarith [neg_le_abs (6-z)]

theorem at_twelve {stops : Set ℝ} (h : ∀ z ∈ stops, z ≤ 9) :
    6 ∈ Heights stops := by
  apply witness (position 3 3 5 9 9) 12 7
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · intro z hz
    linarith [h z hz, le_abs_self (12-z)]

theorem after_all : 11/2 ∈ Heights {0,6,12} := by
  apply witness (position 1 5 5 7 9) (5/2) 2
  · norm_num [Windows,position]
  · norm_num
  · norm_num
  · intro i
    fin_cases i <;> norm_num [cap,position]
  · norm_num

/-- Two trusted locations anywhere cannot suffice to exclude a level of 6. -/
theorem two_insufficient (s t : ℝ) : 6 ∈ Heights {s,t} := by
  by_cases hs : 3 ≤ s
  · by_cases ht : 3 ≤ t
    · exact at_zero (by simp [hs,ht])
    by_cases hu : s ≤ 9
    · exact at_twelve (by simp [hu, show t ≤ 9 by linarith])
    exact at_six (by simp [show 9 ≤ s by linarith, show t ≤ 3 by linarith])
  · by_cases ht : t ≤ 9
    · exact at_twelve (by simp [ht, show s ≤ 9 by linarith])
    exact at_six (by simp [show 9 ≤ t by linarith, show s ≤ 3 by linarith])

/-- Every other listed first stop leaves the original worst case possible. -/
theorem alternatives (z : ℝ) (hz : z ∈ ({0,3,9,12} : Set ℝ)) :
    IsGreatest (Heights {z}) (25/4) := by
  refine ⟨?_, bound0 _⟩
  have h : z ≤ 9/2 ∨ 15/2 ≤ z := by
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl <;> norm_num
  rcases h with hl|hr
  · exact peak_right (by simp [hl])
  · exact peak_left (by simp [hr])

/-- Exact sequence when the selected stops each certify an upper bound of 3.
The original threshold includes equality, so both cases with peak 6 remain open. -/
theorem plan :
    IsGreatest (Heights ∅) (25/4) ∧
    IsGreatest (Heights {6}) 6 ∧
    IsGreatest (Heights {0,6}) 6 ∧
    IsGreatest (Heights {0,6,12}) (11/2) :=
  ⟨⟨peak_left (by simp), bound0 _⟩,
   ⟨at_zero (by norm_num), bound6 (by simp)⟩,
   ⟨at_twelve (by norm_num), bound6 (by simp)⟩,
   ⟨after_all, bound3⟩⟩

#print axioms plan
#print axioms alternatives
#print axioms two_insufficient

end Transect.Plan

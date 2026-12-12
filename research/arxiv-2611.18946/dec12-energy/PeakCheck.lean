import PeakBound

namespace Storage.Checked.Case_PeakCheck
open Storage.Robust

noncomputable section
private def s0 : Slot := ⟨(10), (10), by norm_num, 0, 0⟩
private def s1 : Slot := ⟨(10), (10), by norm_num, 0, 0⟩
private def s2 : Slot := ⟨(0), (0), by norm_num, 0, 0⟩
private def s3 : Slot := ⟨(0), (0), by norm_num, 0, 0⟩
private def slots : List Slot := [s0, s1, s2, s3]

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem least : IsLeast {P : ℝ | 0 ≤ P ∧ Viable (2) (4) (4) (2) (setCap P slots) (2)} (9) := by
  refine minimum (by norm_num) ?_ ?_
  · refine LowerBound.energy [] [s0, s1, s2, s3] _ _ rfl
      (Line.demand s0 (Line.demand s1 (Line.stop [s2, s3]))) (by decide) ?_
    norm_num [ceiling, plan, back, min_def, max_def, s0, s1, s2, s3]
  · norm_num [slots, setCap, plan, back, Interval.contains, min_def, max_def, s0, s1, s2, s3]

end
end Storage.Checked.Case_PeakCheck
#print axioms Storage.Checked.Case_PeakCheck.least

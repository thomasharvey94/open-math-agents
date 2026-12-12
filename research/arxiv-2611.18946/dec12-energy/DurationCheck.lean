import EfficiencyBound

namespace Storage.Checked.Power_DurationCheck
open Storage.Efficient
noncomputable section

def eta : Efficiency := ⟨(9/10), (9/10), by norm_num, by norm_num, by norm_num, by norm_num⟩
def s0 : Period := ⟨⟨(8), (8), by norm_num, 0, 0⟩, (3/2), by norm_num⟩
def s1 : Period := ⟨⟨(6), (6), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s2 : Period := ⟨⟨(2), (2), by norm_num, 0, 0⟩, (1), by norm_num⟩
def slots : List Period := [s0, s1, s2]

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem least : IsLeast {P : ℝ | 0 ≤ P ∧ Viable eta (2) (3) (4) (2) (setCap P slots) (2)} (34/5) := by
  refine minimum (by norm_num) ?_ ?_
  · refine LowerBound.energy [] [s0, s1, s2] _ _ rfl
      (Line.delivering s0 (Line.stop [s1, s2])) (by norm_num [eta, s0, s1, s2]) ?_
    norm_num [ceiling, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2]
  · norm_num [slots, setCap, Storage.Robust.Interval.contains, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2]

end
end Storage.Checked.Power_DurationCheck
#print axioms Storage.Checked.Power_DurationCheck.least

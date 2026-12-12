import EfficiencyBound

namespace Storage.Checked.Power_LossCheck
open Storage.Efficient
noncomputable section

def eta : Efficiency := ⟨(9/10), (9/10), by norm_num, by norm_num, by norm_num, by norm_num⟩
def s0 : Period := ⟨⟨(3), (5), by norm_num, 0, 0⟩, (1), by norm_num⟩
def s1 : Period := ⟨⟨(9), (11), by norm_num, 0, 0⟩, (1), by norm_num⟩
def s2 : Period := ⟨⟨(1), (3), by norm_num, 0, 0⟩, (1), by norm_num⟩
def s3 : Period := ⟨⟨(7), (9), by norm_num, 0, 0⟩, (1), by norm_num⟩
def slots : List Period := [s0, s1, s2, s3]

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem least : IsLeast {P : ℝ | 0 ≤ P ∧ Viable eta (2) (4) (4) (1) (setCap P slots) (1)} (46/5) := by
  refine minimum (by norm_num) ?_ ?_
  · refine LowerBound.energy [s0] [s1, s2, s3] _ _ rfl
      (Line.delivering s1 (Line.stop [s2, s3])) (by norm_num [eta, s0, s1, s2, s3]) ?_
    norm_num [ceiling, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2, s3]
  · norm_num [slots, setCap, Storage.Robust.Interval.contains, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2, s3]

end
end Storage.Checked.Power_LossCheck
#print axioms Storage.Checked.Power_LossCheck.least

import EfficiencyBound

namespace Storage.Checked.Power_RechargeCheck
open Storage.Efficient
noncomputable section

def eta : Efficiency := ⟨(9/10), (9/10), by norm_num, by norm_num, by norm_num, by norm_num⟩
def s0 : Period := ⟨⟨(0), (0), by norm_num, 0, 0⟩, (1), by norm_num⟩
def s1 : Period := ⟨⟨(8), (8), by norm_num, 0, 0⟩, (2), by norm_num⟩
def slots : List Period := [s0, s1]

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem least : IsLeast {P : ℝ | 0 ≤ P ∧ Viable eta (8) (8) (8) (0) (setCap P slots) (0)} (1600/281) := by
  refine minimum (by norm_num) ?_ ?_
  · refine LowerBound.energy [] [s0, s1] _ _ rfl
      (Line.charging s0 (Line.delivering s1 (Line.terminal))) (by norm_num [eta, s0, s1]) ?_
    norm_num [ceiling, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1]
  · norm_num [slots, setCap, Storage.Robust.Interval.contains, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1]

end
end Storage.Checked.Power_RechargeCheck
#print axioms Storage.Checked.Power_RechargeCheck.least

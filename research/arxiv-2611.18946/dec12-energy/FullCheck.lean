import EfficiencyBound

namespace Storage.Checked.Power_FullCheck
open Storage.Efficient
noncomputable section

def eta : Efficiency := ⟨(9/10), (9/10), by norm_num, by norm_num, by norm_num, by norm_num⟩
def s0 : Period := ⟨⟨(0), (2678/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s1 : Period := ⟨⟨(0), (2678/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s2 : Period := ⟨⟨(0), (2678/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s3 : Period := ⟨⟨(0), (541/5), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s4 : Period := ⟨⟨(0), (541/5), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s5 : Period := ⟨⟨(0), (541/5), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s6 : Period := ⟨⟨(0), (5951/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s7 : Period := ⟨⟨(0), (5789/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s8 : Period := ⟨⟨(0), (1147/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s9 : Period := ⟨⟨(0), (6871/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s10 : Period := ⟨⟨(0), (3787/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s11 : Period := ⟨⟨(0), (1439/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s12 : Period := ⟨⟨(0), (4247/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s13 : Period := ⟨⟨(0), (9143/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s14 : Period := ⟨⟨(0), (4869/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s15 : Period := ⟨⟨(0), (198), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s16 : Period := ⟨⟨(0), (198), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s17 : Period := ⟨⟨(0), (10171/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s18 : Period := ⟨⟨(0), (10387/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s19 : Period := ⟨⟨(0), (5464/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s20 : Period := ⟨⟨(0), (5329/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s21 : Period := ⟨⟨(0), (5302/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s22 : Period := ⟨⟨(0), (2099/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s23 : Period := ⟨⟨(0), (211), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s24 : Period := ⟨⟨(0), (2099/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s25 : Period := ⟨⟨(0), (5329/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s26 : Period := ⟨⟨(0), (5329/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s27 : Period := ⟨⟨(0), (5329/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s28 : Period := ⟨⟨(0), (2099/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s29 : Period := ⟨⟨(0), (211), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s30 : Period := ⟨⟨(0), (10441/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s31 : Period := ⟨⟨(0), (4977/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s32 : Period := ⟨⟨(0), (963/5), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s33 : Period := ⟨⟨(0), (9359/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s34 : Period := ⟨⟨(0), (8331/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s35 : Period := ⟨⟨(0), (779/5), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s36 : Period := ⟨⟨(0), (277/2), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s37 : Period := ⟨⟨(0), (3111/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s38 : Period := ⟨⟨(0), (5843/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s39 : Period := ⟨⟨(0), (1147/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s40 : Period := ⟨⟨(0), (2678/25), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s41 : Period := ⟨⟨(0), (1017/10), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s42 : Period := ⟨⟨(0), (4869/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s43 : Period := ⟨⟨(0), (4977/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s44 : Period := ⟨⟨(0), (5031/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s45 : Period := ⟨⟨(0), (4869/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s46 : Period := ⟨⟨(0), (4977/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def s47 : Period := ⟨⟨(0), (5031/50), by norm_num, 0, 0⟩, (1/2), by norm_num⟩
def slots : List Period := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47]

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem least : IsLeast {P : ℝ | 0 ≤ P ∧ Viable eta (200) (100) (100) (200) (setCap P slots) (200)} (17887/95) := by
  refine minimum (by norm_num) ?_ ?_
  · refine LowerBound.energy [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13] [s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47] _ _ rfl
      (Line.delivering s14 (Line.delivering s15 (Line.delivering s16 (Line.delivering s17 (Line.delivering s18 (Line.delivering s19 (Line.delivering s20 (Line.delivering s21 (Line.delivering s22 (Line.delivering s23 (Line.delivering s24 (Line.delivering s25 (Line.delivering s26 (Line.delivering s27 (Line.delivering s28 (Line.delivering s29 (Line.delivering s30 (Line.delivering s31 (Line.delivering s32 (Line.stop [s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])))))))))))))))))))) (by norm_num [eta, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47]) ?_
    norm_num [ceiling, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47]
  · norm_num [slots, setCap, Storage.Robust.Interval.contains, eta, draw, lowerFlow, upperFlow, plan, back, min_def, max_def, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47]

end
end Storage.Checked.Power_FullCheck
#print axioms Storage.Checked.Power_FullCheck.least

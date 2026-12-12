import Capacity
import LossCheck

/-! Sizing example with uncertain demand under the two proposed grid limits. -/
namespace Storage.Checked.Power_LossCheck
open Storage.Efficient
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private theorem band (P : ℝ) : Nonnegative eta 4 (setCap P slots) := by
  intro s hs
  simp only [slots,setCap,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl <;>
    norm_num [draw,eta,upperFlow,s0,s1,s2,s3,min_def]

/-- The entire feasible design region. The start and end charge must agree. -/
theorem eight (B x : ℝ) :
    Viable eta B 4 4 x (setCap 8 slots) x ↔
      10/3 ≤ B ∧ 19/30 ≤ x ∧ x + 10/9 ≤ B := by
  rw [design_iff (band 8)]
  norm_num [Summary.start,Summary.canCycle,summary,advance,slots,setCap,
    draw,eta,lowerFlow,upperFlow,min_def,max_def,s0,s1,s2,s3]

theorem least_capacity (B : ℝ) :
    (∃ x, Viable eta B 4 4 x (setCap 8 slots) x) ↔ 10/3 ≤ B := by
  simp only [eight]
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    exact ⟨19/30,h,le_rfl,by linarith⟩

theorem band_at_minimum (x : ℝ) :
    Viable eta (10/3) 4 4 x (setCap 8 slots) x ↔ 19/30 ≤ x ∧ x ≤ 20/9 := by
  rw [eight]
  constructor
  · rintro ⟨_,h,l⟩
    exact ⟨h,by linarith⟩
  · rintro ⟨h,l⟩
    exact ⟨le_rfl,h,by linarith⟩

/-- No finite battery capacity can make the 7 kW limit work. -/
theorem seven (B x : ℝ) : ¬Viable eta B 4 4 x (setCap 7 slots) x := by
  rw [design_iff (band 7)]
  norm_num [Summary.start,Summary.canCycle,summary,advance,slots,setCap,
    draw,eta,lowerFlow,upperFlow,min_def,max_def,s0,s1,s2,s3]

end
end Storage.Checked.Power_LossCheck

#print axioms Storage.Checked.Power_LossCheck.eight
#print axioms Storage.Checked.Power_LossCheck.least_capacity
#print axioms Storage.Checked.Power_LossCheck.band_at_minimum
#print axioms Storage.Checked.Power_LossCheck.seven

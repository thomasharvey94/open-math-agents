import SanctuaryCheck
import Capacity
import FullStart
import FullCheck
import AdvanceNotice

/-! Exact 48-slot design calculation using the interval data in sanctuary.json. -/
namespace Storage.Checked.Power_SanctuaryCheck
open Storage.Efficient
noncomputable section

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

private theorem floors : ∀ s ∈ slots, s.lo = 0 ∧ s.floor = 0 := by
  simp only [slots,List.forall_mem_cons,List.not_mem_nil,false_implies]
  repeat' first | constructor | rfl | intro

private theorem low (P : ℝ) : ZeroLows (setCap P slots) := by
  intro s h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact (floors t ht).1

private theorem nonnegative (P : ℝ) : Nonnegative eta 100 (setCap P slots) := by
  intro s h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := floors t ht
  norm_num [upperFlow,draw,a,b,min_def]

theorem guarded_least :
    IsLeast {P : ℝ | 0 ≤ P ∧ Guarded eta 200 100 100 100 (setCap P slots) 100} (74351/375) := by
  constructor
  · exact ⟨least.1.1,(guarded_iff (low _)).mpr least.1.2⟩
  · intro p h
    exact least.2 ⟨h.1,(guarded_iff (low _)).mp h.2⟩

private theorem noExports (P : ℝ) : NoExports (setCap P slots) := by
  intro s h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact (floors t ht).2.ge

/-- Minimize the peak over all possible initial charges of a 200 kWh store. -/
theorem best_over_all_starts :
    IsLeast {P : ℝ | 0 ≤ P ∧ ∃ x, Guarded eta 200 100 100 x (setCap P slots) x} (17887/95) := by
  have base : IsLeast {P : ℝ | 0 ≤ P ∧ Viable eta 200 100 100 200 (setCap P slots) 200}
      (17887/95) := Storage.Checked.Power_FullCheck.least
  constructor
  · exact ⟨base.1.1,200,(guarded_iff (low _)).mpr base.1.2⟩
  · intro p h
    have full := (guarded_full_iff (low p) (noExports p)).mp h.2
    exact base.2 ⟨h.1,(guarded_iff (low _)).mp full⟩

private theorem span : Notice.width slots = 5464/25 := by
  norm_num [Notice.width,slots,max_def,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47]

/-- No choice of capacity or starting charge can improve the minimum
fixed-schedule cap for these uncertainty ranges and no exports. -/
theorem advance_minimum :
    IsLeast {P : ℝ | 0 ≤ P ∧ ∃ B x, Notice.Fixed eta B 100 100 x (setCap P slots) x}
      (5464/25) := by
  have base := Notice.least_fixed least
  rw [span,max_eq_right (show (74351/375:ℝ) ≤ 5464/25 by norm_num)] at base
  constructor
  · exact ⟨base.1.1,200,100,base.1.2⟩
  · rintro p ⟨nonneg,B,x,h⟩
    have w := ((Notice.fixed_iff nonneg).mp h).2
    rwa [span] at w

theorem target_190 (B x : ℝ) :
    Guarded eta B 100 100 x (setCap 190 slots) x ↔ 1637/9 ≤ x ∧ x ≤ B := by
  rw [guarded_iff (low 190),design_iff (nonnegative 190)]
  norm_num [Summary.start,Summary.canCycle,summary,advance,slots,setCap,
    draw,eta,lowerFlow,upperFlow,min_def,max_def,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47]
  grind

end
end Storage.Checked.Power_SanctuaryCheck

#print axioms Storage.Checked.Power_SanctuaryCheck.guarded_least
#print axioms Storage.Checked.Power_SanctuaryCheck.best_over_all_starts
#print axioms Storage.Checked.Power_SanctuaryCheck.target_190
#print axioms Storage.Checked.Power_SanctuaryCheck.advance_minimum

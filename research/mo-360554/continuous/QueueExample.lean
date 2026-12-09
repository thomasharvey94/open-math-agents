import ExecutableProbability
import Twelve

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_360554

/-- Among twelve independent uniform arrivals in an hour, some half-hour
has exactly ten arrivals with probability 155/1024. -/
theorem queue_half_hour :
    sampleLaw 1 12 {x | window 1 (1/2) 10 12 x} = 155/1024 := by
  have h := conditional_scan_probability_scaled 2 1 10 12 (by decide) (1/2) (by norm_num)
  rw [Twelve.hitWords_card] at h
  norm_num at h ⊢
  rw [h]
  have hr : (620 / 4096 : ℝ) = 155 / 1024 := by norm_num
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4096),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 1024), ENNReal.ofReal_ofNat]
    using congrArg ENNReal.ofReal hr

end OMA.S_mo_360554

#print axioms OMA.S_mo_360554.queue_half_hour

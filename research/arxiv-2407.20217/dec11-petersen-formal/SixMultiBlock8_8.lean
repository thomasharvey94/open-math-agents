import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_8_8 : allExtras 8 3 0 (baseWord 8 8) = true := by decide +kernel
theorem bound_8_9 : allExtras 8 3 0 (baseWord 8 9) = true := by decide +kernel
theorem bound_8_10 : allExtras 8 3 0 (baseWord 8 10) = true := by decide +kernel
theorem bound_8_11 : allExtras 8 3 0 (baseWord 8 11) = true := by decide +kernel
theorem bound_8_12 : allExtras 8 3 0 (baseWord 8 12) = true := by decide +kernel
theorem bound_8_13 : allExtras 8 3 0 (baseWord 8 13) = true := by decide +kernel
theorem bound_8_14 : allExtras 8 3 0 (baseWord 8 14) = true := by decide +kernel
theorem bound_8_15 : allExtras 8 3 0 (baseWord 8 15) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

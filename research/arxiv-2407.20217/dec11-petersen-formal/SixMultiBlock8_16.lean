import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_8_16 : allExtras 8 3 0 (baseWord 8 16) = true := by decide +kernel
theorem bound_8_17 : allExtras 8 3 0 (baseWord 8 17) = true := by decide +kernel
theorem bound_8_18 : allExtras 8 3 0 (baseWord 8 18) = true := by decide +kernel
theorem bound_8_19 : allExtras 8 3 0 (baseWord 8 19) = true := by decide +kernel
theorem bound_8_20 : allExtras 8 3 0 (baseWord 8 20) = true := by decide +kernel
theorem bound_8_21 : allExtras 8 3 0 (baseWord 8 21) = true := by decide +kernel
theorem bound_8_22 : allExtras 8 3 0 (baseWord 8 22) = true := by decide +kernel
theorem bound_8_23 : allExtras 8 3 0 (baseWord 8 23) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

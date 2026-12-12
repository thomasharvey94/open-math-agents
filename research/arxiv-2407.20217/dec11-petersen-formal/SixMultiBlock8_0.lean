import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_8_0 : allExtras 8 3 0 (baseWord 8 0) = true := by decide +kernel
theorem bound_8_1 : allExtras 8 3 0 (baseWord 8 1) = true := by decide +kernel
theorem bound_8_2 : allExtras 8 3 0 (baseWord 8 2) = true := by decide +kernel
theorem bound_8_3 : allExtras 8 3 0 (baseWord 8 3) = true := by decide +kernel
theorem bound_8_4 : allExtras 8 3 0 (baseWord 8 4) = true := by decide +kernel
theorem bound_8_5 : allExtras 8 3 0 (baseWord 8 5) = true := by decide +kernel
theorem bound_8_6 : allExtras 8 3 0 (baseWord 8 6) = true := by decide +kernel
theorem bound_8_7 : allExtras 8 3 0 (baseWord 8 7) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

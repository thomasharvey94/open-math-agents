import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_12 : allExtras 7 4 0 (baseWord 7 12) = true := by decide +kernel
theorem bound_7_13 : allExtras 7 4 0 (baseWord 7 13) = true := by decide +kernel
theorem bound_7_14 : allExtras 7 4 0 (baseWord 7 14) = true := by decide +kernel
theorem bound_7_15 : allExtras 7 4 0 (baseWord 7 15) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

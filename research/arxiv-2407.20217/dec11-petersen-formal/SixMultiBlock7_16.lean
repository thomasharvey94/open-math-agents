import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_16 : allExtras 7 4 0 (baseWord 7 16) = true := by decide +kernel
theorem bound_7_17 : allExtras 7 4 0 (baseWord 7 17) = true := by decide +kernel
theorem bound_7_18 : allExtras 7 4 0 (baseWord 7 18) = true := by decide +kernel
theorem bound_7_19 : allExtras 7 4 0 (baseWord 7 19) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

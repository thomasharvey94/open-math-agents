import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_0 : allExtras 7 4 0 (baseWord 7 0) = true := by decide +kernel
theorem bound_7_1 : allExtras 7 4 0 (baseWord 7 1) = true := by decide +kernel
theorem bound_7_2 : allExtras 7 4 0 (baseWord 7 2) = true := by decide +kernel
theorem bound_7_3 : allExtras 7 4 0 (baseWord 7 3) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

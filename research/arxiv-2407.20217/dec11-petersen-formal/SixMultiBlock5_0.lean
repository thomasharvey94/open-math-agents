import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_5_0 : allExtras 5 6 0 (baseWord 5 0) = true := by decide +kernel
theorem bound_5_1 : allExtras 5 6 0 (baseWord 5 1) = true := by decide +kernel
theorem bound_5_2 : allExtras 5 6 0 (baseWord 5 2) = true := by decide +kernel
theorem bound_5_3 : allExtras 5 6 0 (baseWord 5 3) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

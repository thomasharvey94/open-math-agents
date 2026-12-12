import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_0 : allExtras 6 5 0 (baseWord 6 0) = true := by decide +kernel
theorem bound_6_1 : allExtras 6 5 0 (baseWord 6 1) = true := by decide +kernel
theorem bound_6_2 : allExtras 6 5 0 (baseWord 6 2) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

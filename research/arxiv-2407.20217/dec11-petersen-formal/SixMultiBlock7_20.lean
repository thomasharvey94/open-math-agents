import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_20 : allExtras 7 4 0 (baseWord 7 20) = true := by decide +kernel
theorem bound_7_21 : allExtras 7 4 0 (baseWord 7 21) = true := by decide +kernel
theorem bound_7_22 : allExtras 7 4 0 (baseWord 7 22) = true := by decide +kernel
theorem bound_7_23 : allExtras 7 4 0 (baseWord 7 23) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

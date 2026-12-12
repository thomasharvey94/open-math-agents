import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_8 : allExtras 7 4 0 (baseWord 7 8) = true := by decide +kernel
theorem bound_7_9 : allExtras 7 4 0 (baseWord 7 9) = true := by decide +kernel
theorem bound_7_10 : allExtras 7 4 0 (baseWord 7 10) = true := by decide +kernel
theorem bound_7_11 : allExtras 7 4 0 (baseWord 7 11) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

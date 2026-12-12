import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_5_8 : allExtras 5 6 0 (baseWord 5 8) = true := by decide +kernel
theorem bound_5_9 : allExtras 5 6 0 (baseWord 5 9) = true := by decide +kernel
theorem bound_5_10 : allExtras 5 6 0 (baseWord 5 10) = true := by decide +kernel
theorem bound_5_11 : allExtras 5 6 0 (baseWord 5 11) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

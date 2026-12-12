import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_5_12 : allExtras 5 6 0 (baseWord 5 12) = true := by decide +kernel
theorem bound_5_13 : allExtras 5 6 0 (baseWord 5 13) = true := by decide +kernel
theorem bound_5_14 : allExtras 5 6 0 (baseWord 5 14) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

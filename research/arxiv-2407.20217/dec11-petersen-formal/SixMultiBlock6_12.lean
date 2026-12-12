import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_12 : allExtras 6 5 0 (baseWord 6 12) = true := by decide +kernel
theorem bound_6_13 : allExtras 6 5 0 (baseWord 6 13) = true := by decide +kernel
theorem bound_6_14 : allExtras 6 5 0 (baseWord 6 14) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

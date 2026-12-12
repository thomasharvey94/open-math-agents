import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_15 : allExtras 6 5 0 (baseWord 6 15) = true := by decide +kernel
theorem bound_6_16 : allExtras 6 5 0 (baseWord 6 16) = true := by decide +kernel
theorem bound_6_17 : allExtras 6 5 0 (baseWord 6 17) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

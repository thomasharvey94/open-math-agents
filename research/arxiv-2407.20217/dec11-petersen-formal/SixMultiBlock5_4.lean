import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_5_4 : allExtras 5 6 0 (baseWord 5 4) = true := by decide +kernel
theorem bound_5_5 : allExtras 5 6 0 (baseWord 5 5) = true := by decide +kernel
theorem bound_5_6 : allExtras 5 6 0 (baseWord 5 6) = true := by decide +kernel
theorem bound_5_7 : allExtras 5 6 0 (baseWord 5 7) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_7_4 : allExtras 7 4 0 (baseWord 7 4) = true := by decide +kernel
theorem bound_7_5 : allExtras 7 4 0 (baseWord 7 5) = true := by decide +kernel
theorem bound_7_6 : allExtras 7 4 0 (baseWord 7 6) = true := by decide +kernel
theorem bound_7_7 : allExtras 7 4 0 (baseWord 7 7) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

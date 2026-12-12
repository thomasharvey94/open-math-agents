import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_6 : allExtras 6 5 0 (baseWord 6 6) = true := by decide +kernel
theorem bound_6_7 : allExtras 6 5 0 (baseWord 6 7) = true := by decide +kernel
theorem bound_6_8 : allExtras 6 5 0 (baseWord 6 8) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

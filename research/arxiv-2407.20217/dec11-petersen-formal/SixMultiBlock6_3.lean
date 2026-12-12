import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_3 : allExtras 6 5 0 (baseWord 6 3) = true := by decide +kernel
theorem bound_6_4 : allExtras 6 5 0 (baseWord 6 4) = true := by decide +kernel
theorem bound_6_5 : allExtras 6 5 0 (baseWord 6 5) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_18 : allExtras 6 5 0 (baseWord 6 18) = true := by decide +kernel
theorem bound_6_19 : allExtras 6 5 0 (baseWord 6 19) = true := by decide +kernel
theorem bound_6_20 : allExtras 6 5 0 (baseWord 6 20) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

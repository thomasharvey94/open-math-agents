import SixMultiTests

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem bound_6_9 : allExtras 6 5 0 (baseWord 6 9) = true := by decide +kernel
theorem bound_6_10 : allExtras 6 5 0 (baseWord 6 10) = true := by decide +kernel
theorem bound_6_11 : allExtras 6 5 0 (baseWord 6 11) = true := by decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti

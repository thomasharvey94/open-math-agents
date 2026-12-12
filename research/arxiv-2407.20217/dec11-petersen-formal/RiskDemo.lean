import RiskDemoGraph

namespace OMA.S_arxiv_2407_20217.Risk.Demo
open Finset

set_option maxHeartbeats 1200000

/-- The Work on NS row of maintenance-results.json. With the paid events
absent, East can reach every other site directly. The four adverse rows
isolate North, South, North and West, respectively. -/
theorem work_NS :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links {4} hits) p = x}
      (33 / 10000) := by
  rw [← show ((33 : ℕ) : ℝ) = 33 by norm_num]
  refine plan {0,2,3,7} ![{0},{3,4},{2,5},{1,7}] ![30,1,1,1] 33
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · apply connected 1
    unfold rooted step Endpoints
    decide +kernel
  · intro j
    fin_cases j
    · apply cut {0} <;> decide +kernel
    · apply cut {2} <;> decide +kernel
    · apply cut {0} <;> decide +kernel
    · apply cut {3} <;> decide +kernel

/-- With all six links available for service before events, the three
adverse rows isolate North, split the diagonals apart and isolate West. -/
theorem baseline :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links ∅ hits) p = x}
      (3 / 10000) := by
  rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num]
  refine plan {3,6,7} ![{0,6},{2,3,4,5},{1,7}] ![1,1,1] 3
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · apply connected 1
    unfold rooted step Endpoints
    decide +kernel
  · intro j
    fin_cases j
    · apply cut {0} <;> decide +kernel
    · apply cut {0,2} <;> decide +kernel
    · apply cut {3} <;> decide +kernel

end OMA.S_arxiv_2407_20217.Risk.Demo

#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.work_NS
#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.baseline

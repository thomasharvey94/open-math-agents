import RiskDemoGraph

namespace OMA.S_arxiv_2407_20217.Risk.Demo

set_option maxHeartbeats 1200000

/-- The priced events are ES, NS and EW faults, just as for the baseline.
The adverse scenarios split the diagonals or isolate West or North. -/
theorem work_NE :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links {0} hits) p = x}
      (3 / 10000) := by
  rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num]
  refine plan {3,6,7} ![{3,4,5},{1,7},{1,6}] ![1,1,1] 3
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · apply connected 1
    unfold rooted step Endpoints
    decide +kernel
  · intro j
    fin_cases j
    · apply cut {0,2} <;> decide +kernel
    · apply cut {3} <;> decide +kernel
    · apply cut {0} <;> decide +kernel

/-- Work on SW has the same maximum outage probability as work on NE.
Their maximizing tables are different. -/
theorem work_SW :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links {2} hits) p = x}
      (3 / 10000) := by
  rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num]
  refine plan {3,6,7} ![{0,6},{1,7},{2,3,5}] ![1,1,1] 3
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · apply connected 1
    unfold rooted step Endpoints
    decide +kernel
  · intro j
    fin_cases j
    · apply cut {0} <;> decide +kernel
    · apply cut {3} <;> decide +kernel
    · apply cut {0,2} <;> decide +kernel

/-- During work on EW, road works alone can isolate West. The other
three rows each use one unit of remaining event capacity. -/
theorem work_EW :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links {5} hits) p = x}
      (13 / 10000) := by
  rw [← show ((13 : ℕ) : ℝ) = 13 by norm_num]
  refine plan {1,3,4,6} ![{1},{0,6},{4,5},{2,3}] ![10,1,1,1] 13
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  · apply connected 2
    unfold rooted step Endpoints
    decide +kernel
  · intro j
    fin_cases j
    · apply cut {3} <;> decide +kernel
    · apply cut {0} <;> decide +kernel
    · apply cut {3} <;> decide +kernel
    · apply cut {1} <;> decide +kernel

end OMA.S_arxiv_2407_20217.Risk.Demo

#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.work_NE
#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.work_SW
#print axioms OMA.S_arxiv_2407_20217.Risk.Demo.work_EW

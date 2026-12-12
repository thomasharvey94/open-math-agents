import Phantom

namespace Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

/-- Views 0, 3 and 5 retain distance at least five after any one
flagged deletion, using exactly 7+10+10 detector bins. -/
theorem one_view_lost :
    separation [(1,1,false),(1,2,true)] = 5 ∧
    separation [(1,1,false),(2,1,true)] = 5 ∧
    separation [(1,2,true),(2,1,true)] = 6 := by
  refine ⟨optimal_cheap,?_,?_⟩ <;> decide +kernel

end Projection
#print axioms Projection.one_view_lost

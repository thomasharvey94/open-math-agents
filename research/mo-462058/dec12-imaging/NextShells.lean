import Decoder

namespace OMA.S_mo_462058.Fold

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem next_cases : ∀ n ∈ List.range 10, canDecode (15+n) = true := by
  decide +kernel

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.next_cases

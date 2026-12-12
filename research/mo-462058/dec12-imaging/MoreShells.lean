import Decoder

namespace OMA.S_mo_462058.Fold

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem more_cases : ∀ n ∈ List.range 8, canDecode (25+n) = true := by
  decide +kernel

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.more_cases

import TwinCheck

namespace OMA.S_mo_462058.Fold

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem thirty_three : canDecodePair 33 = true := by decide +kernel

theorem thirty_four : canDecode 34 = true := by decide +kernel

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.thirty_three
#print axioms OMA.S_mo_462058.Fold.thirty_four

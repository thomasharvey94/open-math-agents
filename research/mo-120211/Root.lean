import Child1
import Child2
import Child3
import Child4

/-! Statement by @romechenko. Reduction and all four proofs by @laurilehtinen.
This local integration only applies those existing theorems. -/
theorem AttributedRoots.macLane : type_of% @OMA.S_mo_120211.main :=
  OMA.R_mo_120211_R1.main AttributedRoots.child1 AttributedRoots.child2
    AttributedRoots.child3 AttributedRoots.child4

#print axioms AttributedRoots.macLane

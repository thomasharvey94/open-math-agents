import Phantom

namespace Projection
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

-- A pair of mask indices for every ordered pair of views.
def witness : List (List (Nat × Nat)) :=
  [[(2,3),(7,16),(2,3),(8,31),(2,3),(8,31)],
   [(7,16),(2,5),(8,46),(2,5),(8,46),(2,5)],
   [(2,3),(8,46),(21,23),(0,3),(12,23),(11,49)],
   [(8,31),(2,5),(0,3),(19,23),(12,35),(11,23)],
   [(2,3),(8,46),(12,23),(12,35),(12,23),(0,2)],
   [(8,31),(2,5),(11,49),(11,23),(0,2),(11,23)]]

def checkPair (i j : Nat) : Bool :=
  let (r,s) := (witness.getD i []).getD j (0,0)
  let a := masks.getD r []
  let b := masks.getD s []
  let vs := [views.getD i (0,0,false), views.getD j (0,0,false)]
  let limit := if i == j || (i < 2 && j < 2) then 0 else
    if i < 2 || j < 2 then 5 else 6
  r < masks.length && s < masks.length && a != b &&
    diff (code vs a) (code vs b) <= limit

theorem all_upper :
    ((List.range 6).all fun i => (List.range 6).all fun j => checkPair i j) = true := by
  decide +kernel

end Projection
#print axioms Projection.family_size
#print axioms Projection.all_upper

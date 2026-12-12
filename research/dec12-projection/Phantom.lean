import Mathlib

/-! A complete finite check for an exact, binary line-sum model.
Each row records the two occupied x coordinates in the 4 by 4 grid. -/
namespace Projection
abbrev Row := Nat × Nat
abbrev Mask := List Row
abbrev View := Nat × Nat × Bool

def rows : List Row := [(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]

def balanced (m : Mask) : Bool :=
  [0,1,2,3].all fun x =>
    (m.countP fun r => r.1 == x || r.2 == x) == 2

def masks : List Mask := do
  let a ← rows
  let b ← rows
  let c ← rows
  let d ← rows
  let m := [a,b,c,d]
  if balanced m then [m] else []

def views : List View :=
  [(1,1,false),(1,1,true),(1,2,false),(1,2,true),(2,1,false),(2,1,true)]

def scan (m : Mask) (v : View) : List Nat :=
  let coords := m.zipIdx.flatMap fun (r,y) =>
    let off := v.2.1 * (if v.2.2 then 3-y else y)
    [v.1*r.1 + off, v.1*r.2 + off]
  (List.range (1+3*(v.1+v.2.1))).map fun i => coords.count i

def code (vs : List View) (m : Mask) := vs.flatMap (scan m)

def diff : List Nat → List Nat → Nat
  | x :: xs, y :: ys => (if x == y then 0 else 1) + diff xs ys
  | _, _ => 0

def minimum : List (List Nat) → Nat
  | [] => 100
  | x :: xs => xs.foldl (fun a y => min a (diff x y)) (minimum xs)

def separation (vs : List View) := minimum (masks.map (code vs))

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem family_size : masks.length = 90 := by decide +kernel

theorem optimal_cheap :
    separation [(1,1,false),(1,2,true)] = 5 := by decide +kernel

theorem optimal_two :
    separation [(1,2,false),(1,2,true)] = 6 := by decide +kernel

end Projection
#print axioms Projection.family_size
#print axioms Projection.optimal_cheap
#print axioms Projection.optimal_two

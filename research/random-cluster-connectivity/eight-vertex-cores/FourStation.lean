import Mathlib

/-! A four-vertex, arbitrary-activity instance. The six Boolean choices
    enumerate actual edge sets. All simple paths have length at most three. -/
namespace FourStation

structure Config where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def paths (ab ac ad bc bd cd : Bool) : Bool :=
  ab || (ac && bc) || (ad && bd) || (ac && cd && bd) || (ad && cd && bc)

def count (v : Config) : Nat :=
  let ab := paths v.ab v.ac v.ad v.bc v.bd v.cd
  let ac := paths v.ac v.ab v.ad v.bc v.cd v.bd
  let ad := paths v.ad v.ab v.ac v.bd v.cd v.bc
  let bc := paths v.bc v.ab v.bd v.ac v.cd v.ad
  let bd := paths v.bd v.ab v.bc v.ad v.cd v.ac
  let cd := paths v.cd v.ac v.bc v.ad v.bd v.ab
  1 + (if ab then 0 else 1) + (if ac || bc then 0 else 1)
    + (if ad || bd || cd then 0 else 1)

def service (v : Config) : Bool × Bool :=
  (paths v.ab v.ac v.ad v.bc v.bd v.cd,
   paths v.cd v.ac v.bc v.ad v.bd v.ab)

def weights (q a b c d e f : ℝ) (v : Config) : ℝ :=
  q^(count v) * (if v.ab then a else 1) * (if v.ac then b else 1)
    * (if v.ad then c else 1) * (if v.bc then d else 1)
    * (if v.bd then e else 1) * (if v.cd then f else 1)

def configurations : List Config := [
  ⟨false, false, false, false, false, false⟩,
  ⟨true, false, false, false, false, false⟩,
  ⟨false, true, false, false, false, false⟩,
  ⟨true, true, false, false, false, false⟩,
  ⟨false, false, true, false, false, false⟩,
  ⟨true, false, true, false, false, false⟩,
  ⟨false, true, true, false, false, false⟩,
  ⟨true, true, true, false, false, false⟩,
  ⟨false, false, false, true, false, false⟩,
  ⟨true, false, false, true, false, false⟩,
  ⟨false, true, false, true, false, false⟩,
  ⟨true, true, false, true, false, false⟩,
  ⟨false, false, true, true, false, false⟩,
  ⟨true, false, true, true, false, false⟩,
  ⟨false, true, true, true, false, false⟩,
  ⟨true, true, true, true, false, false⟩,
  ⟨false, false, false, false, true, false⟩,
  ⟨true, false, false, false, true, false⟩,
  ⟨false, true, false, false, true, false⟩,
  ⟨true, true, false, false, true, false⟩,
  ⟨false, false, true, false, true, false⟩,
  ⟨true, false, true, false, true, false⟩,
  ⟨false, true, true, false, true, false⟩,
  ⟨true, true, true, false, true, false⟩,
  ⟨false, false, false, true, true, false⟩,
  ⟨true, false, false, true, true, false⟩,
  ⟨false, true, false, true, true, false⟩,
  ⟨true, true, false, true, true, false⟩,
  ⟨false, false, true, true, true, false⟩,
  ⟨true, false, true, true, true, false⟩,
  ⟨false, true, true, true, true, false⟩,
  ⟨true, true, true, true, true, false⟩,
  ⟨false, false, false, false, false, true⟩,
  ⟨true, false, false, false, false, true⟩,
  ⟨false, true, false, false, false, true⟩,
  ⟨true, true, false, false, false, true⟩,
  ⟨false, false, true, false, false, true⟩,
  ⟨true, false, true, false, false, true⟩,
  ⟨false, true, true, false, false, true⟩,
  ⟨true, true, true, false, false, true⟩,
  ⟨false, false, false, true, false, true⟩,
  ⟨true, false, false, true, false, true⟩,
  ⟨false, true, false, true, false, true⟩,
  ⟨true, true, false, true, false, true⟩,
  ⟨false, false, true, true, false, true⟩,
  ⟨true, false, true, true, false, true⟩,
  ⟨false, true, true, true, false, true⟩,
  ⟨true, true, true, true, false, true⟩,
  ⟨false, false, false, false, true, true⟩,
  ⟨true, false, false, false, true, true⟩,
  ⟨false, true, false, false, true, true⟩,
  ⟨true, true, false, false, true, true⟩,
  ⟨false, false, true, false, true, true⟩,
  ⟨true, false, true, false, true, true⟩,
  ⟨false, true, true, false, true, true⟩,
  ⟨true, true, true, false, true, true⟩,
  ⟨false, false, false, true, true, true⟩,
  ⟨true, false, false, true, true, true⟩,
  ⟨false, true, false, true, true, true⟩,
  ⟨true, true, false, true, true, true⟩,
  ⟨false, false, true, true, true, true⟩,
  ⟨true, false, true, true, true, true⟩,
  ⟨false, true, true, true, true, true⟩,
  ⟨true, true, true, true, true, true⟩]

def Z (u v : Bool) (q a b c d e f : ℝ) : ℝ :=
  (configurations.map (fun x =>
    if service x == (u,v) then weights q a b c d e f x else 0)).sum

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem four_station_correlation (q a b c d e f : ℝ)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ Z true true q a b c d e f * Z false false q a b c d e f -
      Z true false q a b c d e f * Z false true q a b c d e f := by
  simp [Z, configurations, service, weights, count, paths]
  try rw [← sub_nonneg]
  ring_nf
  positivity

#print axioms four_station_correlation
end FourStation

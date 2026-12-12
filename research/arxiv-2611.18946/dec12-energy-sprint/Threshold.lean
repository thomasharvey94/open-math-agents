import Mathlib

/-! Necessary equipment ratings for a 100 kW cap on the warehouse records.
The four inputs are 15-minute average kW on 22 June 2017, starting at
12:15 UTC. Meter extraction and all-day replay are separate checks. -/
namespace Warehouse

theorem energy_floor {B x y p q r s : ℝ}
    (start : x ≤ B) (finish : 0 ≤ y)
    (one : 101.5 - p ≤ 100) (two : 112.628 - q ≤ 100)
    (three : 105.684 - r ≤ 100) (four : 101.94 - s ≤ 100)
    (balance : x - y = (p + q + r + s) * 5 / 18) :
    2719 / 450 ≤ B := by
  norm_num at *
  linarith

theorem power_floor {D p : ℝ}
    (flow : p ≤ D) (grid : 113.312 - p ≤ 100) : 13.312 ≤ D := by
  norm_num at *
  linarith

end Warehouse
#print axioms Warehouse.energy_floor
#print axioms Warehouse.power_floor

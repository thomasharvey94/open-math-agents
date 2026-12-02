import Mathlib

/-! MathOverflow 60191. Roland Bacher's planar boundary ratio on the full class
of compact, full-dimensional nonsymmetric convex polygons with centroid zero.
The Euclidean lengths below exclude all shared boundary portions. -/

namespace OMA.S_mo_60191
open Set MeasureTheory
open scoped Pointwise ENNReal
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ K : Set Plane, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∫z in K,z)=0 → (∃n : ℕ, ∃a b : Fin n→Plane, frontier K=⋃i,segment ℝ (a i) (b i)) →
    K≠ -K → 0<(μH[1] {z∈frontier K | -z∈interior K}).toReal ∧
    (μH[1] {z∈frontier K | -z∉K}).toReal / (μH[1] {z∈frontier K | -z∈interior K}).toReal < 3 := by
  sorry

end OMA.S_mo_60191

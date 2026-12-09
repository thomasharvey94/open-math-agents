import Road
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact

/-! Exact existence and convexity for population-weighted Euclidean tree layouts. -/

namespace RoadOptimum

open OMA.S_mo_98088

variable {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)

private theorem continuous_layout (T : Tree n s) (v : (Fin s → Point d) → Point d)
    (hv : Continuous v) : Continuous fun y => cost W w p y T (v y) := by
  induction T generalizing v with
  | tip i => exact continuous_const.mul (hv.dist continuous_const)
  | fork j l r hl hr =>
    exact ((continuous_const.mul (hv.dist (continuous_apply j))).add
      (hl _ (continuous_apply j))).add (hr _ (continuous_apply j))

private theorem compact_box (a b : ℝ) : IsCompact {v : Point d | inBox a b v} := by
  let B : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc a b}
  have hc : IsCompact B := isCompact_pi_infinite (fun _ : Fin d => isCompact_Icc)
  let f : (Fin d → ℝ) → Point d := WithLp.toLp 2
  have heq : {v : Point d | inBox a b v} = f '' B := by
    ext v
    constructor
    · exact fun h => ⟨WithLp.ofLp v, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [heq]
  exact hc.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

/-- A simultaneous minimizer over the finite topology set and all Euclidean coordinates. -/
theorem minimum (family : Finset (Tree n s)) (hf : family.Nonempty) (root : Point d)
    {a b : ℝ} (hab : a ≤ b) (hroot : inBox a b root) (hp : ∀ i, inBox a b (p i)) :
    ∃ T ∈ family, ∃ y : Fin s → Point d, (∀ j, inBox a b (y j)) ∧
      ∀ U ∈ family, ∀ u : Fin s → Point d, cost W w p y T root ≤ cost W w p u U root := by
  classical
  let B : Set (Fin s → Point d) := {y | ∀ j, inBox a b (y j)}
  have hc : IsCompact B := isCompact_pi_infinite (fun _ : Fin s => compact_box (d := d) a b)
  have hne : B.Nonempty := ⟨fun _ => root, fun _ => hroot⟩
  have each (U : Tree n s) : ∃ y ∈ B, IsMinOn (fun u => cost W w p u U root) B y :=
    hc.exists_isMinOn hne (continuous_layout W w p U _ continuous_const).continuousOn
  choose y hy hmin using each
  obtain ⟨T, hT, hbest⟩ := family.exists_min_image (fun U => cost W w p (y U) U root) hf
  refine ⟨T, hT, y T, hy T, ?_⟩
  intro U hU u
  obtain ⟨u', hu', hle⟩ := RoadCertificate.bounded_layout W w p U root u hab hroot hp
  exact (hbest U hU).trans ((hmin U hu').trans hle)

private theorem mixed_dist (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v x y : Point d) :
    dist (a • u + b • v) (a • x + b • y) ≤ a * dist u x + b * dist v y := by
  simp only [dist_eq_norm]
  rw [show a • u + b • v - (a • x + b • y) = a • (u - x) + b • (v - y) by
    rw [smul_sub, smul_sub]; abel]
  calc
    _ ≤ ‖a • (u - x)‖ + ‖b • (v - y)‖ := norm_add_le _ _
    _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

private theorem mixed_cost (T : Tree n s) (y z : Fin s → Point d)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (q r : Point d) :
    cost W w p (a • y + b • z) T (a • q + b • r) ≤
      a * cost W w p y T q + b * cost W w p z T r := by
  induction T generalizing q r with
  | tip i =>
    have h := mixed_dist a b ha hb q r (p i) (p i)
    rw [← add_smul, hab, one_smul] at h
    have hprice : 0 ≤ price W w (.tip i : Tree n s) := Real.sqrt_nonneg _
    simp only [cost]
    linarith [mul_le_mul_of_nonneg_left h hprice]
  | fork j l r' hl hr =>
    have h := mixed_dist a b ha hb q r (y j) (z j)
    have hprice : 0 ≤ price W w (.fork j l r') := Real.sqrt_nonneg _
    simp only [cost, Pi.add_apply, Pi.smul_apply]
    linarith [mul_le_mul_of_nonneg_left h hprice, hl (y j) (z j), hr (y j) (z j)]

/-- For fixed incidence and terminal populations the Euclidean location problem is convex. -/
theorem convex_cost (T : Tree n s) (root : Point d) :
    ConvexOn ℝ Set.univ (fun y => cost W w p y T root) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  have h := mixed_cost W w p T y z a b ha hb hab root root
  rw [← add_smul, hab, one_smul] at h
  exact h

end RoadOptimum

#print axioms RoadOptimum.minimum
#print axioms RoadOptimum.convex_cost

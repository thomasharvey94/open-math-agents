import Road

/-! Exact discrete divergence identity underlying the population-cut lower certificates. -/

namespace RoadDivergence

open OMA.S_mo_98088
open scoped InnerProductSpace

variable {n s d : ℕ} (p : Fin n → Point d) (y : Fin s → Point d) (z : Fin n → Point d)

noncomputable def edgeWork : Tree n s → Point d → ℝ
  | .tip i, a => ⟪p i - a, z i⟫_ℝ
  | .fork j l r, a => ⟪y j - a, total z (.fork j l r)⟫_ℝ +
      edgeWork l (y j) + edgeWork r (y j)

/-- Each child's load is counted once at its terminal and cancels at interior junctions. -/
theorem work_eq (T : Tree n s) (root : Point d) :
    edgeWork p y z T root = total (fun i => ⟪p i, z i⟫_ℝ) T - ⟪root, total z T⟫_ℝ := by
  induction T generalizing root with
  | tip i => simp [edgeWork, total, inner_sub_left]
  | fork j l r hl hr =>
    simp only [edgeWork, total, inner_sub_left, inner_add_right, hl, hr]
    ring

end RoadDivergence

#print axioms RoadDivergence.work_eq

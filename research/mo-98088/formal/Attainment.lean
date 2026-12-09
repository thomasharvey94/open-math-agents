import Global

/-! The binary optimizer realizes the minimum inside the original n-ary network class. -/

namespace RoadGlobal

open OMA.S_mo_98088 RoadNormalization

variable {n s d : ℕ}

def asNetwork : Tree n s → Network n s
  | .tip i => .terminal i
  | .fork j l r => .junction j (.cons (asNetwork l) (.one (asNetwork r)))

theorem collapse_asNetwork (T : Tree n s) : collapse (asNetwork T) = T := by
  induction T <;> simp [asNetwork, collapse, collect, *]

theorem asNetwork_cost (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (y : Fin s → Point d) (T : Tree n s) (root : Point d) :
    networkCost W w p y (asNetwork T) root = cost W w p y T root := by
  induction T generalizing root with
  | tip i => rfl
  | fork j l r hl hr =>
    have hm (U : Tree n s) : below w (asNetwork U) = total w U := by
      rw [← total_collapse, collapse_asNetwork]
    simp only [asNetwork, networkCost, groupSum, childrenCost, hm, cost, price, total, hl, hr]
    ring

def attainableCosts (n d : ℕ) (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (root : Point d) : Set ℝ :=
  {c | ∃ (s : ℕ) (t : Network n s) (y : Fin s → Point d),
    full (collapse t) ∧ networkCost W w p y t root = c}

/-- The set of unrestricted n-ary layout costs has a least element attained by a
    binary topology in the fixed finite catalogue, with every free point in the terminal box. -/
theorem least_cost (hn : 0 < n) (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (root : Point d) {a b : ℝ} (hab : a ≤ b) (hroot : inBox a b root)
    (hp : ∀ i, inBox a b (p i)) :
    ∃ T ∈ fullTrees n n, ∃ y : Fin n → Point d, (∀ j, inBox a b (y j)) ∧
      IsLeast (attainableCosts n d W w p root) (cost W w p y T root) := by
  obtain ⟨T, hT, y, hy, hmin⟩ := optimal_network hn W w p root hab hroot hp
  refine ⟨T, hT, y, hy, ⟨n, asNetwork T, y, ?_, asNetwork_cost W w p y T root⟩, ?_⟩
  · simpa only [collapse_asNetwork] using (RoadCertificate.full_iff T).mp hT
  · rintro c ⟨s, t, u, ht, rfl⟩
    exact hmin s t u ht

end RoadGlobal

#print axioms RoadGlobal.least_cost

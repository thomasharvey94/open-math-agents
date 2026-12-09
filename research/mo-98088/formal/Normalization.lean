import Optimum

/-! Reduction from arbitrary finite positive branching to full binary trees. -/

namespace RoadNormalization

open OMA.S_mo_98088

mutual
  inductive Network (n s : ℕ)
    | terminal (i : Fin n)
    | junction (j : Fin s) (children : Children n s)
  inductive Children (n s : ℕ)
    | one (t : Network n s)
    | cons (t : Network n s) (others : Children n s)
end

variable {n s d : ℕ}

mutual
  def collapse : Network n s → Tree n s
    | .terminal i => .tip i
    | .junction j ts => collect j ts
  def collect (j : Fin s) : Children n s → Tree n s
    | .one t => collapse t
    | .cons t ts => .fork j (collapse t) (collect j ts)
end

mutual
  def below {A : Type*} [Add A] (q : Fin n → A) : Network n s → A
    | .terminal i => q i
    | .junction _ ts => groupSum q ts
  def groupSum {A : Type*} [Add A] (q : Fin n → A) : Children n s → A
    | .one t => below q t
    | .cons t ts => below q t + groupSum q ts
end

mutual
  theorem total_collapse {A : Type*} [Add A] (q : Fin n → A) (t : Network n s) :
      total q (collapse t) = below q t := by
    cases t with
    | terminal i => rfl
    | junction j ts => exact total_collect q j ts
  theorem total_collect {A : Type*} [Add A] (q : Fin n → A) (j : Fin s) (ts : Children n s) :
      total q (collect j ts) = groupSum q ts := by
    cases ts with
    | one t => exact total_collapse q t
    | cons t ts =>
      simp only [collect, total, groupSum]
      rw [total_collapse q t, total_collect q j ts]
end

variable (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d) (y : Fin s → Point d)

mutual
  noncomputable def networkCost : Network n s → Point d → ℝ
    | .terminal i, q => Real.sqrt (w i * (W - w i)) * dist q (p i)
    | .junction j ts, q =>
      Real.sqrt (groupSum w ts * (W - groupSum w ts)) * dist q (y j) +
        childrenCost ts (y j)
  noncomputable def childrenCost : Children n s → Point d → ℝ
    | .one t, q => networkCost t q
    | .cons t ts, q => networkCost t q + childrenCost ts q
end

private theorem move_parent (T : Tree n s) (a b : Point d) :
    cost W w p y T a ≤ price W w T * dist a b + cost W w p y T b := by
  have h : 0 ≤ price W w T := Real.sqrt_nonneg _
  cases T with
  | tip i =>
    simp only [cost]
    linarith [mul_le_mul_of_nonneg_left (dist_triangle a b (p i)) h]
  | fork j l r =>
    simp only [cost]
    linarith [mul_le_mul_of_nonneg_left (dist_triangle a b (y j)) h]

mutual
  theorem collapse_le (t : Network n s) (q : Point d) :
      cost W w p y (collapse t) q ≤ networkCost W w p y t q := by
    cases t with
    | terminal i => rfl
    | junction j ts =>
      simp only [collapse, networkCost]
      have hm := move_parent W w p y (collect j ts) q (y j)
      rw [price, total_collect] at hm
      linarith [collect_le j ts]
  theorem collect_le (j : Fin s) (ts : Children n s) :
      cost W w p y (collect j ts) (y j) ≤ childrenCost W w p y ts (y j) := by
    cases ts with
    | one t => exact collapse_le t (y j)
    | cons t ts =>
      simp only [collect, cost, dist_self, mul_zero, zero_add, childrenCost]
      exact add_le_add (collapse_le t (y j)) (collect_le j ts)
end

/-- One binary layout also minimizes against every admissible n-ary layout. -/
theorem minimum_over_networks (root : Point d) (hfull : ∃ T : Tree n s, full T)
    {a b : ℝ} (hab : a ≤ b) (hroot : inBox a b root) (hp : ∀ i, inBox a b (p i)) :
    ∃ T ∈ fullTrees n s, ∃ v : Fin s → Point d, (∀ j, inBox a b (v j)) ∧
      ∀ (t : Network n s) (u : Fin s → Point d), full (collapse t) →
        cost W w p v T root ≤ networkCost W w p u t root := by
  obtain ⟨U, hU⟩ := hfull
  have hne : (fullTrees n s).Nonempty := ⟨U, (RoadCertificate.full_iff _).mpr hU⟩
  obtain ⟨T, hT, v, hv, hbest⟩ :=
    RoadOptimum.minimum W w p (fullTrees n s) hne root hab hroot hp
  refine ⟨T, hT, v, hv, ?_⟩
  intro t u ht
  exact (hbest _ ((RoadCertificate.full_iff _).mpr ht) u).trans (collapse_le W w p u t root)

end RoadNormalization

#print axioms RoadNormalization.total_collapse
#print axioms RoadNormalization.collapse_le
#print axioms RoadNormalization.minimum_over_networks

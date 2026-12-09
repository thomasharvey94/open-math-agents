import Normalization
import Mathlib.Data.List.Basic

/-! A single finite catalogue suffices even when comparison networks have arbitrarily many sites. -/

namespace RoadGlobal

open OMA.S_mo_98088 RoadNormalization

variable {n s k d : ℕ}

private def branchLabels : Tree n s → List (Fin s)
  | .tip _ => []
  | .fork j l r => j :: (branchLabels l ++ branchLabels r)

private theorem count (T : Tree n s) : (branchLabels T).length + 1 = (labels T).length := by
  induction T with
  | tip i => rfl
  | fork j l r hl hr =>
    simp [branchLabels, labels]
    omega

private def relabel (f : Fin s → Fin k) : Tree n s → Tree n k
  | .tip i => .tip i
  | .fork j l r => .fork (f j) (relabel f l) (relabel f r)

private theorem relabel_labels (f : Fin s → Fin k) (T : Tree n s) :
    labels (relabel f T) = labels T := by
  induction T <;> simp [relabel, labels, *]

private theorem relabel_total {A : Type*} [Add A] (q : Fin n → A)
    (f : Fin s → Fin k) (T : Tree n s) : total q (relabel f T) = total q T := by
  induction T <;> simp [relabel, total, *]

private theorem relabel_cost (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (y : Fin s → Point d) (v : Fin k → Point d) (f : Fin s → Fin k) (T : Tree n s)
    (hy : ∀ j ∈ branchLabels T, v (f j) = y j) (q : Point d) :
    cost W w p v (relabel f T) q = cost W w p y T q := by
  induction T generalizing q with
  | tip i => rfl
  | fork j l r hl hr =>
    have hj := hy j (by simp [branchLabels])
    have h₁ := hl (fun t ht => hy t (by simp [branchLabels, ht])) (y j)
    have h₂ := hr (fun t ht => hy t (by simp [branchLabels, ht])) (y j)
    simp only [relabel, cost, price, total, relabel_total, hj, h₁, h₂]

/-- Arbitrarily many available site labels compress to n slots, preserving every edge length and cost. -/
theorem canonical_layout (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d) (root : Point d)
    (T : Tree n s) (y : Fin s → Point d) (ht : full T) :
    ∃ U ∈ fullTrees n n, ∃ v : Fin n → Point d, cost W w p v U root = cost W w p y T root := by
  classical
  let js := branchLabels T
  have ht' : (labels T).length = n := by simpa using ht.length_eq
  have hs : js.length < n := by have := count T; dsimp [js]; omega
  let f (j : Fin s) : Fin n := ⟨js.idxOf j, lt_of_le_of_lt (List.idxOf_le_length ..) hs⟩
  let v (k : Fin n) : Point d := (js[k.val]?.map y).getD 0
  have hvalid : full (relabel f T) := by
    unfold full; rw [relabel_labels]; exact ht
  refine ⟨relabel f T, (RoadCertificate.full_iff _).mpr hvalid, v, ?_⟩
  apply relabel_cost
  intro j hj
  simp [v, f, List.getElem?_idxOf (show j ∈ js from hj)]

private def chain (j : Fin n) (i : Fin n) : List (Fin n) → Tree n n
  | [] => .tip i
  | k :: ks => .fork j (.tip i) (chain j k ks)

private theorem labels_chain (j i : Fin n) (is : List (Fin n)) :
    labels (chain j i is) = i :: is := by
  induction is generalizing i with
  | nil => rfl
  | cons k ks h => simp [chain, labels, h]

theorem catalogue_nonempty (hn : 0 < n) : (fullTrees n n).Nonempty := by
  let is := (List.ofFn id : List (Fin n))
  cases he : is with
  | nil =>
    have h : is.length = n := List.length_ofFn
    rw [he] at h
    simp at h
    omega
  | cons i js =>
    refine ⟨chain ⟨0, hn⟩ i js, (RoadCertificate.full_iff _).mpr ?_⟩
    unfold full
    rw [labels_chain, ← he]

/-- For N=n+1 terminals, one attained binary minimum competes with all finite rooted
    networks, including networks with any number of vertices and any positive vertex arity. -/
theorem optimal_network (hn : 0 < n) (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (root : Point d) {a b : ℝ} (hab : a ≤ b) (hroot : inBox a b root)
    (hp : ∀ i, inBox a b (p i)) :
    ∃ T ∈ fullTrees n n, ∃ v : Fin n → Point d, (∀ j, inBox a b (v j)) ∧
      ∀ (s : ℕ) (t : Network n s) (u : Fin s → Point d), full (collapse t) →
        cost W w p v T root ≤ networkCost W w p u t root := by
  obtain ⟨T, hT, v, hv, hmin⟩ :=
    RoadOptimum.minimum W w p (fullTrees n n) (catalogue_nonempty hn) root hab hroot hp
  refine ⟨T, hT, v, hv, ?_⟩
  intro s t u ht
  obtain ⟨U, hU, v', hcost⟩ := canonical_layout W w p root (collapse t) u ht
  exact (hmin U hU v').trans (hcost.trans_le (collapse_le W w p u t root))

/-- A prescribed net gives a feasible additive approximation uniformly over all finite rooted networks. -/
theorem approximate_network (hn : 0 < n) (rootWeight : ℝ) (w : Fin n → ℝ)
    (p : Fin n → Point d) (root : Point d)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hroot : inBox a b root) (hp : ∀ i, inBox a b (p i))
    (grid : Finset (Point d)) (hnet : ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ)
    (hW : 0 ≤ rootWeight + ∑ i, w i) :
    let W := rootWeight + ∑ i, w i
    ∃ T ∈ fullTrees n n, ∃ v : Fin n → Point d, (∀ j, v j ∈ grid) ∧
      ∀ (s : ℕ) (t : Network n s) (u : Fin s → Point d), full (collapse t) →
        cost W w p v T root ≤ networkCost W w p u t root + δ * (2 * (n : ℝ) - 1) * W := by
  dsimp only
  let W := rootWeight + ∑ i, w i
  obtain ⟨T, hT, v, hv, hbest⟩ := RoadCertificate.finite_family W w p root
    (fullTrees n n) (catalogue_nonempty hn) a b δ hab hδ hroot hp grid hnet
  refine ⟨T, hT, v, hv, ?_⟩
  intro s t u ht
  obtain ⟨U, hU, v', hcost⟩ := canonical_layout W w p root (collapse t) u ht
  have hlen : (labels U).length = n := by
    simpa using ((RoadCertificate.full_iff U).mp hU).length_eq
  have bound := RoadCertificate.budget_bound W w hW U
  rw [hlen] at bound
  have hscaled := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 2 * δ)
  have h := hbest U hU v'
  rw [hcost] at h
  linarith [collapse_le W w p u t root]

end RoadGlobal

#print axioms RoadGlobal.canonical_layout
#print axioms RoadGlobal.optimal_network
#print axioms RoadGlobal.approximate_network

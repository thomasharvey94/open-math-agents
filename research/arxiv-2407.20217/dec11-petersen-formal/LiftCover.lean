import LiftArms

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}
variable (h : FullCore G tag)
include h

theorem root_separates (i : ↥(roots G)) : tag (G i).1 ≠ tag (G i).2 := by
  intro eq
  have sub : (univ.image tag).filter (fun v => i ∈ star G tag v) ⊆ {tag (G i).2} := by
    intro v hv
    have hit := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [eq] at hit
    exact mem_singleton.mpr (hit.elim Eq.symm Eq.symm)
  have bad := card_le_card sub
  simp [h.twice i] at bad

theorem nonroot_of_other (i : ↥(roots G)) {k : Fin m}
    (hk : leader h.robust k = i.val) (ne : k ≠ i.val) : k ∈ (roots G)ᶜ := by
  exact mem_compl.mpr (fun root => ne ((leader_fixed h.robust root).symm.trans hk))

theorem must_use (i : ↥(roots G)) {S : Finset (Fin m)}
    (sub : S ⊆ univ.filter (fun j => leader h.robust j = i.val))
    (path : Network.Path G S (h.node (point tag (G i).1)) (h.node (point tag (G i).2))) :
    i.val ∈ S := by
  by_contra hi
  have eq := invariant tag (fun k hk => h.fixed (h.nonroot_of_other i
    (mem_filter.mp (sub hk)).2 (fun e => hi (e ▸ hk)))) path
  rw [h.tag_node,h.tag_node] at eq
  exact h.root_separates i eq

/-- Removing the representative and any other link of its class cannot
separate two branch vertices. All the other classes still link their own
branch vertices, and the quotient stays connected without this class. -/
theorem branch_side (i : ↥(roots G)) {j : Fin m} (hj : leader h.robust j = i.val)
    (cut : PairCut G i.val j) (x y : Fin n) :
    cut.side (h.node (point tag x)) = cut.side (h.node (point tag y)) := by
  let c (z) := cut.side (h.node (point tag z))
  have internal : Respects G (univ.erase i.val) c := by
    intro k hk
    have ki := (mem_erase.mp hk).1
    by_cases root : k ∈ roots G
    · have different : leader h.robust k ≠ i.val := by rwa [leader_fixed h.robust root]
      have on_arm (a : Fin n) (ha : (G k).1 = a ∨ (G k).2 = a) : c a = cut.side a := by
        apply invariant cut.side _ (h.arm a ha)
        intro t ht
        have lt := (mem_filter.mp ht).2
        exact cut.internal t
          (fun e => different (lt.symm.trans (e.symm ▸ leader_fixed h.robust i.property)))
          (fun e => different (lt.symm.trans (e.symm ▸ hj)))
      rw [on_arm _ (Or.inl rfl),on_arm _ (Or.inr rfl)]
      exact cut.internal k ki (fun e => different (e.symm ▸ hj))
    · have same : point tag (G k).1 = point tag (G k).2 :=
        Subtype.ext (h.fixed (mem_compl.mpr root))
      unfold c
      rw [same]
  exact (connected_iff _ _).mp (h.robust i.val) c internal x y

/-- Any path between the two branch vertices using only this class must
use every link in it. This conclusion applies even to paths with repeats. -/
theorem covers (i : ↥(roots G)) {S : Finset (Fin m)}
    (sub : S ⊆ univ.filter (fun j => leader h.robust j = i.val)) (hi : i.val ∈ S)
    (path : Network.Path G S (h.node (point tag (G i).1)) (h.node (point tag (G i).2))) :
    S = univ.filter (fun j => leader h.robust j = i.val) := by
  apply Subset.antisymm sub
  intro j hj
  by_contra absent
  have ne : i.val ≠ j := fun eq => absent (eq ▸ hi)
  have lj := (mem_filter.mp hj).2
  have pair := ((leader_iff h.robust).mp ((leader_fixed h.robust i.property).trans lj.symm)).resolve_left ne
  obtain ⟨cut⟩ := pair.cut h.robust
  let d (x : Fin n) := decide (tag x = tag (G i).1)
  have across : d (G i).1 ≠ d (G i).2 := by simp [d,(h.root_separates i).symm]
  have fixed : Respects G S (flip d cut.side) := by
    intro k hk
    by_cases eq : k=i.val
    · subst k
      exact flip_pair across cut.first
    have tags := h.fixed (h.nonroot_of_other i (mem_filter.mp (sub hk)).2 eq)
    have same := cut.internal k eq (fun e => absent (e ▸ hk))
    unfold flip d
    rw [tags,same]
  have diff : d (h.node (point tag (G i).1)) ≠ d (h.node (point tag (G i).2)) := by
    unfold d
    rw [h.tag_node,h.tag_node]
    exact across
  exact flip_unequal diff (h.branch_side i lj cut _ _) (invariant _ fixed path)

end OMA.S_arxiv_2407_20217.CutShift.FullCore

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.covers

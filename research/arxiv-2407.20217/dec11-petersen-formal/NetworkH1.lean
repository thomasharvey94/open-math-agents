import LiftPackage
import LiftCover

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network Assemble

/-- Recover every chain as a trail, using the original link and site labels. -/
theorem FullCore.routed {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}
    (h : FullCore G tag) : Routed h := by
  refine ⟨h.node,?_⟩
  intro i
  have sub : ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust i.val)) ⊆
      family h.robust i := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (leader_fixed h.robust i.property)⟩
  have p1 := extend_path sub (h.arm (i:=i.val) (G i).1 (Or.inl rfl))
  have p2 := extend_path sub (h.arm (i:=i.val) (G i).2 (Or.inr rfl))
  have via : Network.Path G (family h.robust i) (G i).1 (G i).2 :=
    .single ⟨i.val,mem_filter.mpr ⟨mem_univ _,leader_fixed h.robust i.property⟩,
      Or.inl (Prod.eta _).symm⟩
  obtain ⟨T,inc,walk⟩ := trail_of_path ((p1.trans via).trans (backwards p2))
  have needed := h.must_use i inc walk.path
  have same : T = family h.robust i := h.covers i inc needed walk.path
  rw [← same]
  exact walk

end OMA.S_arxiv_2407_20217.CutShift
#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.routed

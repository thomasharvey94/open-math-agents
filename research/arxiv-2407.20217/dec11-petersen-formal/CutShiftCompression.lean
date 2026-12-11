import CutShiftFailures

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m}

def CoreStep (G : MultiGraph n m) (tag : Fin n → Fin n) (P : Finset (Fin m))
    (u v : Fin n) := ∃ i ∈ roots G, i ∉ P ∧ Endpoints (tag (G i).1,tag (G i).2) u v

/-- All-terminal connectivity on just the components and the retained
labels, with P the set of failed representatives. -/
def CoreConnected (G : MultiGraph n m) (tag : Fin n → Fin n) (P : Finset (Fin m)) :=
  ∀ u ∈ univ.image tag, ∀ v ∈ univ.image tag, Relation.ReflTransGen (CoreStep G tag P) u v

theorem core_iff {tag : Fin n → Fin n} (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b)
    {P : Finset (Fin m)} (sub : P ⊆ roots G) :
    ConnectedWith G Pᶜ ↔ CoreConnected G tag P := by
  constructor
  · intro conn u hu v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    have p := conn a b
    induction p with
    | refl => exact .refl
    | @tail x y _ step ih =>
      specialize ih (mem_univ x) (mem_image_of_mem tag (mem_univ x))
      obtain ⟨i,hi,ends⟩ := step
      by_cases root : i ∈ roots G
      · refine ih.tail ⟨i,root,mem_compl.mp hi,?_⟩
        rcases ends with eq|eq
        · exact Or.inl (by rw [eq])
        · exact Or.inr (by rw [eq])
      · have eq := (rel x y).mpr (.single ⟨i,mem_compl.mpr root,ends⟩)
        rwa [← eq]
  · intro conn a b
    have fibre {x y} (eq : tag x = tag y) : Path G Pᶜ x y :=
      extend_path (fun _ h => mem_compl.mpr (fun h' => mem_compl.mp h (sub h'))) ((rel x y).mp eq)
    have lift {v : Fin n} (p : Relation.ReflTransGen (CoreStep G tag P) (tag a) v) :
        ∃ x, tag x = v ∧ Path G Pᶜ a x := by
      induction p with
      | refl => exact ⟨a,rfl,.refl⟩
      | tail _ step ih =>
        obtain ⟨x,hx,reach⟩ := ih
        obtain ⟨i,_,hi,dir|rev⟩ := step
        · obtain ⟨h1,h2⟩ := Prod.mk.inj dir
          exact ⟨_,h2,(reach.trans (fibre (hx.trans h1.symm))).trans
            (one_link (mem_compl.mpr hi))⟩
        · obtain ⟨h1,h2⟩ := Prod.mk.inj rev
          exact ⟨_,h1,(reach.trans (fibre (hx.trans h2.symm))).trans
            (backwards (one_link (mem_compl.mpr hi)))⟩
    obtain ⟨x,hx,p⟩ := lift (conn _ (mem_image_of_mem tag (mem_univ a))
      _ (mem_image_of_mem tag (mem_univ b)))
    exact p.trans (fibre hx)

theorem retained_labels (r : Robust G) (D : Finset (Fin m)) : D.image (leader r) ⊆ roots G := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact leader_root r i

theorem core_survives_two (r : Robust G) {tag : Fin n → Fin n}
    (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b)
    {i j : Fin m} (hi : i ∈ roots G) (hj : j ∈ roots G) : CoreConnected G tag {i,j} := by
  apply (core_iff rel (insert_subset hi (singleton_subset_iff.mpr hj))).mp
  have eq : ({i,j} : Finset (Fin m))ᶜ = (univ.erase i).erase j := by
    ext k
    simp [and_comm]
  rw [eq]
  exact roots_survive_two r hi hj

/-- A complete all-terminal test for any physical failure set. After
checking that no series class failed twice, test the compressed graph,
which has at most ten vertices and fifteen edges at surplus five. -/
theorem compress (r : Robust G) (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 ∧
      (∀ i ∈ roots G, ∀ j ∈ roots G, CoreConnected G tag {i,j}) ∧
      (∀ D : Finset (Fin m), ConnectedWith G Dᶜ ↔
        Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r))) := by
  obtain ⟨tag,rel,size,v,e⟩ := core_bound r surplus
  refine ⟨tag,size,v,e,fun _ hi _ hj => core_survives_two r rel hi hj,?_⟩
  intro D
  rw [project_failures r D,core_iff rel (retained_labels r D)]

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.compress

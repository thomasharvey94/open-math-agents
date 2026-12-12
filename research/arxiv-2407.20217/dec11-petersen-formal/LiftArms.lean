import LiftDegree

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

theorem ends_incident {x y : Fin n} {i : Fin m} (ends : Endpoints (G i) x y) :
    i ∈ incident G x ∧ i ∈ incident G y := by
  rcases ends with eq|eq <;> simp [eq]

theorem port_at {v : Fin n} {i : ↥(roots G)} (hi : i ∈ star G tag v) :
    ∃ x, tag x = v ∧ i.val ∈ incident G x := by
  rcases (mem_filter.mp hi).2 with ha|hb
  · exact ⟨_,ha,mem_incident.mpr (Or.inl rfl)⟩
  · exact ⟨_,hb,mem_incident.mpr (Or.inr rfl)⟩

variable (h : FullCore G tag)
include h

/-- A fibre with no branch vertex would have only one class of links,
yet its three ports belong to three different series classes. -/
theorem has_branch (v : ↥(univ.image tag)) : ∃ x ∈ branches G, tag x = v.val := by
  by_contra! none
  have small (x) (hx : tag x = v.val) : (incident G x).card ≤ 2 := by
    by_contra! big
    exact none x (mem_branches.mpr big) hx
  have plenty : 1 < (star G tag v.val).card := by rw [(h.degree v.property).1]; decide
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp plenty
  obtain ⟨x,hx,ix⟩ := port_at hi
  obtain ⟨y,hy,jy⟩ := port_at hj
  have spread {z : Fin n} (path : Network.Path G (roots G)ᶜ x z) :
      ∀ k ∈ incident G z, leader h.robust i.val = leader h.robust k := by
    induction path with
    | refl => exact fun _ hk => h.same_at_two (small x hx) ix hk
    | @tail a b old step ih =>
      intro k hk
      obtain ⟨t,ht,ends⟩ := step
      have both := ends_incident ends
      have hb : tag b = v.val := ((h.rel _ _).mpr (old.tail ⟨t,ht,ends⟩)).symm.trans hx
      exact (ih t both.1).trans (h.same_at_two (small b hb) both.2 hk)
  have same := spread ((h.rel _ _).mp (hx.trans hy.symm)) j.val jy
  rw [leader_fixed h.robust i.property,leader_fixed h.robust j.property] at same
  exact ne (Subtype.ext same)

noncomputable def node (h : FullCore G tag) (v : ↥(univ.image tag)) :=
  Classical.choose (h.has_branch v)

theorem tag_node (v : ↥(univ.image tag)) : tag (h.node v) = v.val :=
  (Classical.choose_spec (h.has_branch v)).2

theorem branch_node (v : ↥(univ.image tag)) : h.node v ∈ branches G :=
  (Classical.choose_spec (h.has_branch v)).1

theorem node_injective : Function.Injective h.node := by
  intro v w same
  exact Subtype.ext ((h.tag_node v).symm.trans ((congrArg tag same).trans (h.tag_node w)))

theorem all_branches : univ.image h.node = branches G := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact h.branch_node v
  · rw [card_image_of_injective _ h.node_injective,card_univ,Fintype.card_coe,h.verts]
    exact h.few_branches

theorem eq_node {x : Fin n} (hx : x ∈ branches G) : x = h.node (point tag x) := by
  rw [← h.all_branches] at hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have same : point tag (h.node v) = v := Subtype.ext (h.tag_node v)
  rw [same]

theorem degree_two {x : Fin n} (hx : x ≠ h.node (point tag x)) : (incident G x).card = 2 := by
  have upper := mt (fun big => h.eq_node (mem_branches.mpr big)) hx
  have lower := h.min_degree x
  omega

theorem same_leader {i j : Fin m} {x : Fin n} (hx : x ≠ h.node (point tag x))
    (hi : (G i).1 = x ∨ (G i).2 = x) (hj : (G j).1 = x ∨ (G j).2 = x) :
    leader h.robust i = leader h.robust j :=
  h.same_at_two (h.degree_two hx).le (mem_incident.mpr hi) (mem_incident.mpr hj)

/-- Follow the tree inside a fibre from its branch to any port. Each
intermediate vertex has degree two, hence every step is in the port's class. -/
theorem arm {i : Fin m} (x : Fin n) (hi : (G i).1 = x ∨ (G i).2 = x) :
    Network.Path G ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust i))
      (h.node (point tag x)) x := by
  let v := point tag x
  have reach := (h.rel _ _).mp (show tag (h.node v) = tag x from h.tag_node v)
  suffices go : ∀ y, Network.Path G (roots G)ᶜ (h.node v) y →
      ∀ k ∈ incident G y, Network.Path G
        ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust k)) (h.node v) y from
    go x reach i (mem_incident.mpr hi)
  intro y p
  induction p with
  | refl => exact fun _ _ => .refl
  | @tail a b old step ih =>
    intro k hk
    by_cases eq : b = h.node v
    · rw [eq]
    obtain ⟨t,ht,ends⟩ := step
    have both := ends_incident ends
    have pt : point tag b = v := Subtype.ext
      (((h.rel _ _).mpr (old.tail ⟨t,ht,ends⟩)).symm.trans (h.tag_node v))
    have ne : b ≠ h.node (point tag b) := by rwa [pt]
    have same := h.same_leader ne (mem_incident.mp both.2) (mem_incident.mp hk)
    have prev := ih t both.1
    rw [same] at prev
    exact prev.tail ⟨t,mem_filter.mpr ⟨ht,same⟩,ends⟩

end OMA.S_arxiv_2407_20217.CutShift.FullCore

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.arm

import RegularCore
import QuotientNet

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network

variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

def incident (G : MultiGraph n m) (x : Fin n) : Finset (Fin m) :=
  univ.filter (fun i => (G i).1 = x ∨ (G i).2 = x)

@[simp] theorem mem_incident {i : Fin m} {x : Fin n} :
    i ∈ incident G x ↔ (G i).1 = x ∨ (G i).2 = x := by simp [incident]

def branches (G : MultiGraph n m) : Finset (Fin n) :=
  univ.filter (fun x => 3 ≤ (incident G x).card)

@[simp] theorem mem_branches {x : Fin n} :
    x ∈ branches G ↔ 3 ≤ (incident G x).card := by simp [branches]

theorem total_degree (G : MultiGraph n m) :
    ∑ x, (incident G x).card ≤ 2*m := by
  calc
    _ = ∑ x : Fin n, ∑ i : Fin m, if (G i).1 = x ∨ (G i).2 = x then 1 else 0 := by
      simp only [incident,sum_boole,Nat.cast_id]
    _ = ∑ i : Fin m, ∑ x : Fin n, if (G i).1 = x ∨ (G i).2 = x then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _i : Fin m, 2 := by
      apply sum_le_sum
      intro i _
      simp only [sum_boole,Nat.cast_id]
      have sub : univ.filter (fun x => (G i).1 = x ∨ (G i).2 = x) ⊆ {(G i).1,(G i).2} := by
        intro x hx
        exact mem_insert.mpr ((mem_filter.mp hx).2.imp Eq.symm (fun h => mem_singleton.mpr h.symm))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

variable (h : FullCore G tag)
include h

/-- Every label outside the core belongs to a forest, so identifying its
ends removes exactly one vertex. This also recovers the edge budget. -/
theorem surplus : m = n+5 := by
  obtain ⟨alt,rel,size⟩ := component_labels (discarded_forest h.robust)
  let f (v) (hv : v ∈ univ.image tag) := Classical.choose (mem_image.mp hv)
  have ff (v) (hv : v ∈ univ.image tag) : tag (f v hv) = v :=
    (Classical.choose_spec (mem_image.mp hv)).2
  have eq : (univ.image tag).card = (univ.image alt).card := by
    apply card_bij (fun v hv => alt (f v hv))
    · exact fun _ _ => mem_image_of_mem alt (mem_univ _)
    · intro a ha b hb same
      have tags := (h.rel _ _).mpr ((rel _ _).mp same)
      rwa [ff a ha,ff b hb] at tags
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      refine ⟨tag x,mem_image_of_mem tag (mem_univ x),?_⟩
      exact (rel _ _).mpr ((h.rel _ _).mp (ff _ (mem_image_of_mem tag (mem_univ x))))
  rw [← eq,h.verts,card_compl,Fintype.card_fin,h.edges] at size
  have bound : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
  rw [h.edges] at bound
  omega

theorem leave {S : Finset (Fin m)} (x : Fin n) (conn : ConnectedWith G S) :
    ∃ i ∈ S, i ∈ incident G x := by
  by_contra! none
  let c (y : Fin n) := decide (y = x)
  have fixed : Respects G S c := by
    intro i hi
    have non := none i hi
    simp at non
    simp [c,non.1,non.2]
  have all := (connected_iff _ _).mp conn c fixed
  have sub : univ.image tag ⊆ {tag x} := by
    intro u hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    have same : y=x := by simpa [c] using all y x
    simp [same]
  have bad := card_le_card sub
  simp [h.verts] at bad

theorem min_degree (x : Fin n) : 2 ≤ (incident G x).card := by
  have pos : 0 < m := by rw [h.surplus]; omega
  obtain ⟨i,_,hi⟩ := h.leave x (h.robust ⟨0,pos⟩)
  obtain ⟨j,hj',hj⟩ := h.leave x (h.robust i)
  exact one_lt_card.mpr ⟨j,hj,i,hi,(mem_erase.mp hj').1⟩

theorem same_at_two {i j : Fin m} {x : Fin n} (small : (incident G x).card ≤ 2)
    (hi : i ∈ incident G x) (hj : j ∈ incident G x) :
    leader h.robust i = leader h.robust j := by
  by_cases ne : i = j
  · rw [ne]
  have eq : ({i,j} : Finset (Fin m)) = incident G x :=
    eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) (by simpa [ne] using small)
  apply (leader_iff h.robust).mpr
  refine Or.inr ⟨ne,fun conn => ?_⟩
  obtain ⟨k,hk,here⟩ := h.leave x conn
  rw [← eq] at here
  simp at hk here
  grind

theorem branch_lower (x : Fin n) :
    2 + (if x ∈ branches G then 1 else 0) ≤ (incident G x).card := by
  split_ifs with hx
  · exact mem_branches.mp hx
  · exact h.min_degree x

theorem few_branches : (branches G).card ≤ 10 := by
  have lower := sum_le_sum (s := univ) (fun x _ => h.branch_lower x)
  have upper := lower.trans (total_degree G)
  have all : univ.filter (fun x => x ∈ branches G) = branches G := by ext; simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_boole,all,
    Nat.cast_id,h.surplus] at upper
  omega

end OMA.S_arxiv_2407_20217.CutShift.FullCore

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.few_branches

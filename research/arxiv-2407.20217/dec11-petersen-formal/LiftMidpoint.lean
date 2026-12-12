import LiftCover

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}
variable (h : FullCore G tag)
include h

theorem nonloop (i : Fin m) : (G i).1 ≠ (G i).2 := by
  intro eq
  by_cases hi : i ∈ roots G
  · exact h.root_separates ⟨i,hi⟩ (congrArg tag eq)
  · apply discarded_forest h.robust i (mem_compl.mpr hi)
    rw [eq]

theorem ten_branches : (branches G).card = 10 := by
  rw [← h.all_branches,card_image_of_injective _ h.node_injective,card_univ,Fintype.card_coe,h.verts]

theorem trivalent {x : Fin n} (hx : x ∈ branches G) : (incident G x).card = 3 := by
  apply le_antisymm _ (mem_branches.mp hx)
  by_contra! bad
  have strict : (∑ y, (2 + (if y ∈ branches G then 1 else 0))) < ∑ y, (incident G y).card :=
    sum_lt_sum (fun y _ => h.branch_lower y) ⟨x,mem_univ x,by simpa only [if_pos hx] using bad⟩
  have upper := strict.trans_le (total_degree G)
  have all : univ.filter (fun y => y ∈ branches G) = branches G := by ext; simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_boole,all,
    Nat.cast_id,h.surplus,h.ten_branches] at upper
  omega

theorem degree_node (v : ↥(univ.image tag)) : (incident G (h.node v)).card = 3 :=
  h.trivalent (h.branch_node v)

theorem between_branches (i : Fin m)
    (left : 3 ≤ (incident G (G i).1).card) (right : 3 ≤ (incident G (G i).2).card) :
    i ∈ roots G ∧ univ.filter (fun j => leader h.robust j = i) = {i} := by
  have a := h.eq_node (mem_branches.mpr left)
  have b := h.eq_node (mem_branches.mpr right)
  have hi : i ∈ roots G := by
    by_contra absent
    have same : point tag (G i).1 = point tag (G i).2 :=
      Subtype.ext (h.fixed (mem_compl.mpr absent))
    exact h.nonloop i (a.trans ((congrArg h.node same).trans b.symm))
  refine ⟨hi,Eq.symm (h.covers ⟨i,hi⟩ (singleton_subset_iff.mpr ?_) (mem_singleton_self i) ?_)⟩
  · exact mem_filter.mpr ⟨mem_univ _,leader_fixed h.robust hi⟩
  · change Network.Path G {i} (h.node (point tag (G i).1)) (h.node (point tag (G i).2))
    rw [← a,← b]
    exact one_link (mem_singleton_self i)

/-- Every link in a nonsingleton series class touches a physical midpoint
shared with exactly one other link, and that link has the same representative. -/
theorem midpoint {i j : Fin m} (ne : i ≠ j) (same : leader h.robust i = leader h.robust j) :
    ∃ x : Fin n, ∃ k : Fin m, k ≠ i ∧ incident G x = {i,k} ∧
      leader h.robust k = leader h.robust i := by
  have two : ∃ x : Fin n, i ∈ incident G x ∧ (incident G x).card = 2 := by
    by_cases left : (incident G (G i).1).card = 2
    · exact ⟨_,mem_incident.mpr (Or.inl rfl),left⟩
    by_cases right : (incident G (G i).2).card = 2
    · exact ⟨_,mem_incident.mpr (Or.inr rfl),right⟩
    have min1 := h.min_degree (G i).1
    have min2 := h.min_degree (G i).2
    obtain ⟨root,alone⟩ := h.between_branches i (by omega) (by omega)
    have here : j ∈ univ.filter (fun t => leader h.robust t = i) :=
      mem_filter.mpr ⟨mem_univ _,same.symm.trans (leader_fixed h.robust root)⟩
    rw [alone] at here
    exact (ne (mem_singleton.mp here).symm).elim
  obtain ⟨x,hi,size⟩ := two
  obtain ⟨k,absent,hk⟩ := h.leave x (h.robust i)
  have ki := (mem_erase.mp absent).1
  refine ⟨x,k,ki,?_,h.same_at_two size.le hk hi⟩
  exact Eq.symm (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hk))
    (by simp [size,ki.symm]))

end OMA.S_arxiv_2407_20217.CutShift.FullCore

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.trivalent
#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.midpoint

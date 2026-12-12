import CutBoundary
import CorePolynomial

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network Split
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

noncomputable def point (tag : Fin n → Fin n) (x : Fin n) : ↥(univ.image tag) :=
  ⟨tag x,mem_image_of_mem _ (mem_univ _)⟩

noncomputable def reduced (G : MultiGraph n m) (tag : Fin n → Fin n) :
    Net ↥(univ.image tag) ↥(roots G) :=
  fun i => (point tag (G i).1,point tag (G i).2)

theorem quotient_test (G : MultiGraph n m) (tag : Fin n → Fin n) (D : Finset ↥(roots G)) :
    Working (reduced G tag) D ↔ allowed G tag D := by
  classical
  have lost (i : ↥(roots G)) : i.val ∈ D.image Subtype.val ↔ i ∈ D := by simp
  constructor
  · intro ok a ha b hb
    have lift (x y : ↥(univ.image tag))
        (path : Relation.ReflTransGen (fun u v => ∃ e ∉ D, Endpoints (reduced G tag e) u v) x y) :
        Relation.ReflTransGen (CoreStep G tag (D.image Subtype.val)) x.val y.val := by
      induction path with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨i,hi,ends⟩ := step
        apply ih.tail
        refine ⟨_,i.property,mt (lost i).mp hi,?_⟩
        rcases ends with dir|rev
        · exact Or.inl (congrArg (Prod.map Subtype.val Subtype.val) dir)
        · exact Or.inr (congrArg (Prod.map Subtype.val Subtype.val) rev)
    exact lift ⟨a,ha⟩ ⟨b,hb⟩ (ok _ _)
  · intro ok
    rw [working_iff]
    intro S closed x y
    have consistent {a b : Fin n}
        (path : Relation.ReflTransGen (CoreStep G tag (D.image Subtype.val)) a b) :
        a ∈ S.image Subtype.val ↔ b ∈ S.image Subtype.val := by
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨i,hi,out,ends⟩ := step
        let j : ↥(roots G) := ⟨i,hi⟩
        have rel := closed j (mt (lost j).mpr out)
        have mem (z) : tag z ∈ S.image Subtype.val ↔ point tag z ∈ S := by
          change (point tag z).val ∈ S.image Subtype.val ↔ _
          simp
        have joined : tag (G i).1 ∈ S.image Subtype.val ↔ tag (G i).2 ∈ S.image Subtype.val :=
          (mem _).trans (rel.trans (mem _).symm)
        apply ih.trans
        rcases ends with dir|rev
        · obtain ⟨l,r⟩ := Prod.mk.inj dir
          rw [← l,← r]
          exact joined
        · obtain ⟨l,r⟩ := Prod.mk.inj rev
          rw [← l,← r]
          exact joined.symm
    simpa using consistent (ok x.val x.property y.val y.property)

theorem reduced_strong (r : Robust G) (nonempty : 0 < m)
    (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b) :
    Strong (reduced G tag) := by
  rw [strong_iff]
  intro D small
  rw [quotient_test]
  let P := D.image Subtype.val
  have cap : P.card ≤ 2 := card_image_le.trans small
  have sub : P ⊆ roots G := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact e.property
  apply (core_iff rel sub).mp
  rcases lt_or_eq_of_le cap with less|two
  · by_cases empty : P = ∅
    · rw [empty,compl_empty]
      exact extend_connected (subset_univ _) (r ⟨0,nonempty⟩)
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨i,eq⟩ := card_eq_one.mp (show P.card = 1 by omega)
      have same : Pᶜ = univ.erase i := by ext; simp [eq]
      rw [same]
      exact r i
  · obtain ⟨i,j,_,eq⟩ := card_eq_two.mp two
    have same : Pᶜ = (univ.erase i).erase j := by ext; simp [eq,and_comm]
    rw [same]
    exact roots_survive_two r (sub (by simp [eq])) (sub (by simp [eq]))

end OMA.S_arxiv_2407_20217.CutShift
#print axioms OMA.S_arxiv_2407_20217.CutShift.reduced_strong

import CutShiftOrder

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)}

def Forest (G : MultiGraph n m) (S : Finset (Fin m)) :=
  ∀ e ∈ S, ¬ Path G (S.erase e) (G e).1 (G e).2

theorem invariant {α : Type} {a b : Fin n} (tag : Fin n → α)
    (fixed : ∀ e ∈ S, tag (G e).1 = tag (G e).2) (p : Path G S a b) : tag a = tag b := by
  induction p with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i,hi,eq|eq⟩ := step
    · exact ih.trans (by simpa only [eq] using fixed i hi)
    · exact ih.trans (by simpa only [eq] using (fixed i hi).symm)

theorem one_link {e : Fin m} (he : e ∈ S) : Path G S (G e).1 (G e).2 :=
  .single ⟨e,he,Or.inl (Prod.eta _).symm⟩

private theorem merge_image (tag : Fin n → Fin n) (a b : Fin n) (ne : tag a ≠ tag b) :
    univ.image (fun x => if tag x = tag a then tag b else tag x) =
    (univ.image tag).erase (tag a) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    split_ifs
    · exact mem_erase.mpr ⟨ne.symm,mem_image_of_mem tag (mem_univ b)⟩
    · exact mem_erase.mpr ⟨by assumption,mem_image_of_mem tag (mem_univ x)⟩
  · intro hv
    obtain ⟨diff,hv⟩ := mem_erase.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨x,hx,if_neg diff⟩

/-- Contracting a forest removes exactly one vertex per discarded link. -/
theorem component_labels (forest : Forest G S) :
    ∃ tag : Fin n → Fin n, (∀ a b, tag a = tag b ↔ Path G S a b) ∧
      (univ.image tag).card + S.card = n := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,?_,by simp⟩
    intro x y
    constructor
    · intro eq
      change x=y at eq
      subst y
      exact .refl
    · exact invariant id (by simp)
  | @insert e T he ih =>
    have old : Forest G T := by
      intro i hi path
      apply forest i (mem_insert_of_mem hi)
      exact extend_path (erase_subset_erase i (subset_insert e T)) path
    obtain ⟨tag,rel,size⟩ := ih old
    let a := (G e).1
    let b := (G e).2
    have ne : tag a ≠ tag b := by
      intro eq
      apply forest e (mem_insert_self _ _)
      rw [erase_insert he]
      exact (rel a b).mp eq
    let next (x : Fin n) := if tag x = tag a then tag b else tag x
    have st (x y : Fin n) (eq : tag x = tag y) : Path G (insert e T) x y :=
      extend_path (subset_insert e T) ((rel x y).mp eq)
    have step : Path G (insert e T) a b := one_link (mem_insert_self e T)
    refine ⟨next,?_,?_⟩
    · intro x y
      constructor
      · intro eq
        unfold next at eq
        by_cases hx : tag x = tag a <;> by_cases hy : tag y = tag a <;>
          simp only [if_pos, hx, hy] at eq
        · exact st x y (hx.trans hy.symm)
        · exact ((st x a hx).trans step).trans (st b y eq)
        · exact (st x b eq).trans (backwards ((st y a hy).trans step))
        · exact st x y eq
      · apply invariant next
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · change next a = next b
          simp [next]
        · have eq := (rel _ _).mpr (one_link (G:=G) h)
          unfold next
          rw [eq]
    · unfold next
      rw [merge_image tag a b ne,card_erase_of_mem (mem_image_of_mem tag (mem_univ a)),
        card_insert_of_notMem he]
      have pos := card_pos.mpr (show (univ.image tag).Nonempty from
        ⟨tag a,mem_image_of_mem tag (mem_univ a)⟩)
      omega

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.component_labels

import Mathlib

/-! Exact reserve test for a simultaneous assignment after arbitrary withdrawals.
Each task needs one resource, and each available resource can serve one task. -/
namespace ReserveStaff
open Finset
variable {J W : Type} [Finite J] [DecidableEq W]

def Feasible (t : J → Finset W) :=
  ∃ f : J → W, Function.Injective f ∧ ∀ j, f j ∈ t j

def Robust (t : J → Finset W) (q : ℕ) :=
  ∀ removed : Finset W, removed.card ≤ q → Feasible (fun j => t j \ removed)

def Margin (t : J → Finset W) (q : ℕ) :=
  ∀ s : Finset J, s.Nonempty → s.card + q ≤ (s.biUnion t).card

theorem remove_union (t : J → Finset W) (s : Finset J) (a : Finset W) :
    s.biUnion (fun j => t j \ a) = s.biUnion t \ a := by
  ext w
  simp only [mem_biUnion,mem_sdiff]
  grind

theorem robust_iff (t : J → Finset W) (q : ℕ) : Robust t q ↔ Margin t q := by
  constructor
  · intro good s hs
    let c := s.biUnion t
    obtain ⟨a,sub,card⟩ := exists_subset_card_eq (min_le_right q c.card)
    have ok := good a (card.trans_le (min_le_left _ _))
    have h := (all_card_le_biUnion_card_iff_exists_injective _).mpr ok s
    rw [remove_union] at h
    have num := card_sdiff_add_card_inter c a
    rw [inter_eq_right.mpr sub] at num
    change s.card ≤ (c \ a).card at h
    change s.card + q ≤ c.card
    have := card_pos.mpr hs
    omega
  · intro margin a ha
    apply (all_card_le_biUnion_card_iff_exists_injective _).mp
    intro s
    rw [remove_union]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    have h := margin s hs
    have e := card_sdiff_add_card_inter (s.biUnion t) a
    have sub : (s.biUnion t ∩ a).card ≤ a.card := card_le_card inter_subset_right
    omega

/-- The extra q tasks in a test have the same eligibility as its anchor task. -/
def project (q : ℕ) (anchor : J) : J ⊕ Fin q → J :=
  Sum.elim id (fun _ => anchor)

def Test (t : J → Finset W) (q : ℕ) (anchor : J) :=
  Feasible (t ∘ project q anchor)

/-- Only one ordinary matching certificate per task is necessary. -/
theorem tests_iff (t : J → Finset W) (q : ℕ) : (∀ a, Test t q a) ↔ Robust t q := by
  classical
  rw [robust_iff]
  constructor
  · intro tests s nonempty
    obtain ⟨a,ha⟩ := nonempty
    let u := s.disjSum (univ : Finset (Fin q))
    have h := (all_card_le_biUnion_card_iff_exists_injective (t ∘ project q a)).mpr (tests a) u
    have size : u.card = s.card + q := by simp [u]
    rw [← size]
    apply h.trans
    apply card_le_card
    intro w hw
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hw
    apply mem_biUnion.mpr
    refine ⟨project q a j,?_,h⟩
    cases j with
    | inl x => exact inl_mem_disjSum.mp hj
    | inr x => exact ha
  · intro margin a
    apply (all_card_le_biUnion_card_iff_exists_injective (t ∘ project q a)).mp
    intro u
    rcases u.eq_empty_or_nonempty with rfl|hu
    · simp
    let s := u.image (project q a)
    have small : u ⊆ s.disjSum (univ : Finset (Fin q)) := by
      intro y hy
      cases y with
      | inl x => exact inl_mem_disjSum.mpr (mem_image.mpr ⟨_,hy,rfl⟩)
      | inr x => exact inr_mem_disjSum.mpr (mem_univ x)
    have count := card_le_card small
    rw [card_disjSum,card_univ,Fintype.card_fin] at count
    apply (count.trans (margin s (hu.image _))).trans
    apply card_le_card
    intro w hw
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨x,hx,h⟩

end ReserveStaff
#print axioms ReserveStaff.tests_iff

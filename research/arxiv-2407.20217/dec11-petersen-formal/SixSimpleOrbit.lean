import SixSimpleData
import FiveSort

namespace OMA.S_arxiv_2407_20217.SixSimple

open Finset
abbrev Index := Fin 1365

def omitted (i : Index) : Finset (Fin 15) :=
  let c := packed[i.val]?.getD 0
  {Fin.ofNat 15 (c%16),Fin.ofNat 15 (c/16%16),Fin.ofNat 15 (c/256%16),Fin.ofNat 15 (c/4096%16)}

def shape (i : Index) : Shape := Fin.ofNat 9 ((packed[i.val]?.getD 0)/65536%16)

def perm (i : Index) (j : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (((packed[i.val]?.getD 0)/1048576/8^j.val)%8)

def inverse (i : Index) (j : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (((packed[i.val]?.getD 0)/1048576/8^(j.val+6))%8)

def mask (S : Finset (Fin 15)) : ℕ := ∑ j ∈ S, 2^j.val

def Checks (i : Index) : Prop :=
  (omitted i).card = 4 ∧
  (∀ j, inverse i (perm i j) = j) ∧
  ∀ e, kind (perm i (rep (shape i) e).1, perm i (rep (shape i) e).2) ∉ omitted i

instance (i : Index) : Decidable (Checks i) := by unfold Checks; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checked : ∀ i, Checks i := by decide +kernel

theorem sorted : ∀ i : Fin 1364, mask (omitted i.castSucc) < mask (omitted i.succ) := by
  decide +kernel

theorem covered (S : Finset (Fin 15)) (hs : S.card = 4) :
    ∃ i, omitted i = S := by
  have ordered : StrictMono (fun i => mask (omitted i)) := Fin.strictMono_iff_lt_succ.mpr sorted
  have inj : Function.Injective omitted := fun _ _ h => ordered.injective (congrArg mask h)
  have complete : Finset.univ.image omitted = (univ : Finset (Fin 15)).powersetCard 4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨i,_,rfl⟩ := mem_image.mp hT
      exact mem_powersetCard.mpr ⟨subset_univ _,(checked i).1⟩
    · rw [card_image_of_injective _ inj,card_powersetCard,card_univ,card_univ]
      decide
  have h : S ∈ Finset.univ.image omitted := by rw [complete]; exact mem_powersetCard.mpr ⟨subset_univ _,hs⟩
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact ⟨i,e⟩

end OMA.S_arxiv_2407_20217.SixSimple
#print axioms OMA.S_arxiv_2407_20217.SixSimple.covered

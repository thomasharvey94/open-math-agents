import SixMultiTests
import SixMultiSort
import SixMultiTen

namespace OMA.S_arxiv_2407_20217.SixMulti

/-- Replace the last n placeholders by the indicated physical connections. -/
def fill (n : ℕ) (f : Link → Link) (R : Network) : Network :=
  fun i => if 11-n ≤ i.val then R (f i) else R i

theorem allExtras_bounds (q n lo : ℕ) (f : Link → Link) (R : Network) (w : ℕ)
    (space : q+n ≤ 11) (few : ∀ i, (f i).val < q)
    (sorted : ∀ i j : Link, q ≤ i.val → i ≤ j → f i ≤ f j)
    (lower : ∀ i : Link, 11-n ≤ i.val → lo ≤ (f i).val)
    (word : Represents R w) (check : allExtras q n lo w = true) :
    Bounds (fill n f R) := by
  induction n generalizing lo R w with
  | zero =>
    have eq : fill 0 f R = R := by
      funext i
      exact if_neg (by omega)
    rw [eq]
    exact tested_bounds word (of_decide_eq_true check)
  | succ n ih =>
    let a : Link := ⟨11-(n+1),by omega⟩
    have ha : a.val = 11-(n+1) := rfl
    have aq : q ≤ a.val := by omega
    have lowerA := lower a ha.ge
    have smallA := few a
    rw [allExtras,List.all_eq_true] at check
    have passed := check ((f a).val-lo) (List.mem_range.mpr (by omega))
    have wrap (i : Link) : Fin.ofNat 11 i.val = i := by
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [Nat.add_sub_of_le lowerA,← ha,wrap a,wrap (f a)] at passed
    have eq : fill (n+1) f R = fill n f (duplicate R a (f a)) := by
      funext i
      have fa : f i ≠ a := by
        intro h
        have lt := few i
        rw [h] at lt
        omega
      by_cases e : i=a
      · subst i
        simp [fill,duplicate,ha]
      · have ne : i.val ≠ a.val := fun h => e (Fin.ext h)
        have cmp : 11-(n+1) ≤ i.val ↔ 11-n ≤ i.val := by omega
        simp only [fill,duplicate,if_neg e,if_neg fa,cmp]
    rw [eq]
    apply ih (f a).val _ _ (by omega) _ (word.duplicate_word a (f a)) passed
    intro i hi
    exact sorted a i aq (show a.val ≤ i.val by omega)

def Words (q : ℕ) := ∀ s : Fin (size q), Represents (base q s.val) (baseWord q s.val)

theorem certified {q : ℕ} (classification : Complete q) (words : Words q)
    (enum : Enumerated q) (G : Network) (loopless : Loopless G) (sz : (support G).card = q) :
    Bounds G := by
  obtain ⟨s,⟨c⟩⟩ := classification G loopless sz
  have small : q ≤ 11 := sz.ge.trans (support_le G)
  obtain ⟨f,hf,first,sorted,⟨r⟩⟩ := c.sorted sz small
  have bounds := allExtras_bounds q (11-q) 0 f _ _ (by omega) hf sorted
    (fun _ _ => Nat.zero_le _) (words s) (enum s)
  have eq : fill (11-q) f (base q s.val) = (fun i => base q s.val (f i)) := by
    funext i
    unfold fill
    split
    · rfl
    · rw [first i (by omega)]
  rw [eq] at bounds
  exact transfer r.symm bounds

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.certified


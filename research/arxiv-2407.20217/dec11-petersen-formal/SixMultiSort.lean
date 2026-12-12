import SixMultiCover

namespace OMA.S_arxiv_2407_20217.SixMulti
open Finset

/-- Choose one physical label per distinct pair first, in the representative's order. -/
private theorem arrange (f : Link → Link) (q : ℕ) (small : q ≤ 11)
    (surj : ∀ j : Link, j.val < q → ∃ i, f i = j) :
    ∃ p : Equiv.Perm Link, ∀ i : Link, i.val < q → f (p i) = i := by
  induction q with
  | zero => exact ⟨Equiv.refl _,fun i hi => by omega⟩
  | succ q ih =>
    obtain ⟨p,prev⟩ := ih (by omega) (fun j hj => surj j (by omega))
    let a : Link := ⟨q,by omega⟩
    obtain ⟨b,hb⟩ := surj a (by exact Nat.lt_succ_self _)
    refine ⟨(Equiv.swap a (p.symm b)).trans p,?_⟩
    intro i hi
    by_cases eq : i=a
    · subst i; simp [hb]
    · have ne : i.val ≠ q := fun e => eq (Fin.ext e)
      have old := prev i (by omega)
      have neq : i ≠ p.symm b := by
        intro h
        have same : p i = b := p.eq_symm_apply.mp h
        rw [same,hb] at old
        exact eq old.symm
      simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne eq neq] using old

/-- Sort the remaining labels without disturbing the designated labels. -/
private theorem sort_tail (q : ℕ) (f : Link → Link) :
    ∃ p : Equiv.Perm Link, (∀ i : Link, i.val < q → p i = i) ∧
      ∀ i j : Link, q ≤ i.val → i ≤ j → f (p i) ≤ f (p j) := by
  by_cases h : q < 11
  · let a : Link := ⟨q,h⟩
    let S : Finset Link := univ.filter (fun i => q ≤ i.val)
    have mem (i : Link) : i ∈ S ↔ q ≤ i.val := by simp [S]
    obtain ⟨b,hb,least⟩ := exists_min_image S f ⟨a,(mem a).mpr le_rfl⟩
    have bl := (mem _).mp hb
    let τ := Equiv.swap a b
    have fixed (i : Link) (hi : i.val < q) : τ i = i := by
      exact Equiv.swap_apply_of_ne_of_ne (fun e => (Nat.ne_of_lt hi) (Fin.ext_iff.mp e))
        (fun e => by subst i; omega)
    obtain ⟨p,hp,sorted⟩ := sort_tail (q+1) (f ∘ τ)
    refine ⟨p.trans τ,?_,?_⟩
    · intro i hi
      rw [Equiv.trans_apply,hp i (by omega),fixed _ hi]
    · intro i j hi hij
      by_cases eq : i=a
      · subst i
        rw [Equiv.trans_apply,hp a (Nat.lt_succ_self q)]
        have swap : τ a = b := Equiv.swap_apply_left _ _
        rw [swap]
        apply least
        apply (mem _).mpr
        by_contra! lt
        have fix : (p.trans τ) ((p.trans τ) j) = (p.trans τ) j := by
          exact (Equiv.trans_apply p τ ((p.trans τ) j)).trans
            ((congrArg τ (hp _ (by omega))).trans (fixed _ lt))
        have eq' := (p.trans τ).injective fix
        rw [eq'] at lt
        exact (show q ≤ j.val from hij).not_gt lt
      · have ne : i.val ≠ q := fun e => eq (Fin.ext e)
        exact sorted i j (by omega) hij
  · exact ⟨Equiv.refl _,fun i _ => rfl,fun i _ hi _ => by omega⟩
termination_by 11-q

theorem Cover.sorted {q : ℕ} {G R : Network} (c : Cover q G R)
    (size : (support G).card = q) (small : q ≤ 11) :
    ∃ f : Link → Link, (∀ i, (f i).val < q) ∧ (∀ i : Link, i.val < q → f i = i) ∧
      (∀ i j : Link, q ≤ i.val → i ≤ j → f i ≤ f j) ∧
      Nonempty (MultiGraphRelabel G (fun i => R (f i))) := by
  obtain ⟨p,arranged⟩ := arrange c.f q small (c.reached size)
  obtain ⟨t,fixed,sorted⟩ := sort_tail q (c.f ∘ p)
  let e := t.trans p
  refine ⟨c.f ∘ e,fun i => c.small _,?_,sorted,?_⟩
  · intro i hi
    change c.f (p (t i)) = i
    rw [fixed _ hi,arranged _ hi]
  · refine ⟨MultiGraphRelabel.ofEndpoints c.v e.symm ?_⟩
    intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using c.ends i

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.Cover.sorted


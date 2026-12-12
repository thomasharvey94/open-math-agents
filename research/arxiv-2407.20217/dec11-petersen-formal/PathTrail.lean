import Trail
import SpanningLinks

namespace OMA.S_arxiv_2407_20217.Assemble
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)} {a b : Fin n}

private theorem first_link (p : Path G S a b) :
    a = b ∨ ∃ i ∈ S, ∃ z, Endpoints (G i) a z ∧ Path G (S.erase i) z b := by
  induction p with
  | refl => exact .inl rfl
  | @tail u w _ step ih =>
    obtain ⟨j,hj,ends⟩ := step
    rcases ih with rfl|⟨i,hi,z,inc,rest⟩
    · exact .inr ⟨j,hj,w,ends,.refl⟩
    by_cases eq : j=i
    · subst j
      have one : a = w ∨ z = w := by unfold Endpoints at inc ends; grind
      rcases one with h|h
      · exact .inl h
      · exact .inr ⟨i,hi,z,inc,by rw [h]⟩
    exact .inr ⟨i,hi,z,inc,rest.tail ⟨j,mem_erase.mpr ⟨eq,hj⟩,ends⟩⟩

private theorem prepend {z : Fin n} {i : Fin m} (hi : i ∉ S)
    (ends : Endpoints (G i) a z) (h : Trail G S z b) : Trail G (insert i S) a b := by
  obtain ⟨vs,es,start,finish,edges⟩ := h
  let next (j : Fin S.card) : ↥(insert i S) := ⟨es j,mem_insert_of_mem (es j).property⟩
  let f : Fin (S.card+1) → ↥(insert i S) := Fin.cons ⟨i,mem_insert_self _ _⟩ next
  have onto : Function.Surjective f := by
    rintro ⟨e,he⟩
    rcases mem_insert.mp he with rfl|old
    · exact ⟨0,rfl⟩
    obtain ⟨j,hj⟩ := es.surjective ⟨e,old⟩
    exact ⟨j.succ,Subtype.ext (by simp [f,next,hj])⟩
  have sizes : Fintype.card (Fin (S.card+1)) = Fintype.card ↥(insert i S) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_insert_of_notMem hi]
  let equiv := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,sizes⟩)
  let seq : ℕ → Fin n := fun k => Nat.casesOn k a vs
  have chain (j : Fin (S.card+1)) :
      Endpoints (G (equiv j)) (seq j.val) (seq (j.val+1)) := by
    change Endpoints (G (f j)) _ _
    cases j using Fin.cases with
    | zero => change Endpoints (G i) a (vs 0); rw [start]; exact ends
    | succ j =>
      simp only [f,Fin.cons_succ,next,Fin.val_succ]
      exact edges j
  unfold Trail
  rw [card_insert_of_notMem hi]
  exact ⟨seq,equiv,rfl,finish,chain⟩

theorem trail_of_path (p : Path G S a b) : ∃ T ⊆ S, Trail G T a b := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases first_link p with rfl|⟨i,hi,z,ends,rest⟩
    · refine ⟨∅,empty_subset _,fun _ => a,Fintype.equivOfCardEq
        (by rw [Fintype.card_fin,Fintype.card_coe]),rfl,rfl,?_⟩
      intro j
      exact (Nat.not_lt_zero _ j.isLt).elim
    obtain ⟨T,sub,h⟩ := ih (S.erase i) (erase_ssubset hi) rest
    exact ⟨insert i T,insert_subset hi (sub.trans (erase_subset _ _)),
      prepend (fun e => notMem_erase _ _ (sub e)) ends h⟩

theorem Trail.path (h : Trail G S a b) : Path G S a b := by
  obtain ⟨vs,es,rfl,rfl,edges⟩ := h
  suffices ∀ k, k ≤ S.card → Path G S (vs 0) (vs k) from this S.card le_rfl
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail ⟨_,(es ⟨k,hk⟩).property,edges ⟨k,hk⟩⟩

end OMA.S_arxiv_2407_20217.Assemble
#print axioms OMA.S_arxiv_2407_20217.Assemble.trail_of_path

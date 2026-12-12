import SplitChoice

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Working (G : Net V E) (D : Finset E) :=
  ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ D, Endpoints (G i) u v) a b

def Closed (G : Net V E) (D : Finset E) (S : Finset V) :=
  ∀ i ∉ D, (G i).1 ∈ S ↔ (G i).2 ∈ S

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem working_iff (G : Net V E) (D : Finset E) :
    Working G D ↔ ∀ S : Finset V, Closed G D S → ∀ a b, a ∈ S ↔ b ∈ S := by
  classical
  constructor
  · intro ok S closed a b
    have path := ok a b
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,dir|rev⟩ := step
      · exact ih.trans (by simpa [dir] using closed i hi)
      · exact ih.trans (by simpa [rev] using (closed i hi).symm)
  · intro test a b
    let R := fun u v => ∃ i ∉ D, Endpoints (G i) u v
    let S := univ.filter (fun x => Relation.ReflTransGen R a x)
    have closed : Closed G D S := by
      intro i hi
      simp only [S,mem_filter,mem_univ,true_and]
      constructor
      · exact fun p => p.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
      · exact fun p => p.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩
    exact (mem_filter.mp ((test S closed a b).mp
      (mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩))).2

def cut (G : Net V E) (S : Finset V) :=
  univ.filter (fun i => ¬((G i).1 ∈ S ↔ (G i).2 ∈ S))

omit [Fintype V] [DecidableEq E] in
theorem boundary_card (G : Net V E) (S : Finset V) : boundary G S = (cut G S).card := by
  unfold boundary cut
  calc
    _ = ∑ i, if ¬((G i).1 ∈ S ↔ (G i).2 ∈ S) then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      simp [cost]
    _ = _ := by simp only [sum_boole,Nat.cast_id]

omit [DecidableEq E] in
theorem strong_iff (G : Net V E) : Strong G ↔ ∀ D : Finset E, D.card ≤ 2 → Working G D := by
  constructor
  · intro strong D small
    rw [working_iff]
    intro S closed a b
    by_cases empty : S = ∅
    · simp [empty]
    by_cases full : S = univ
    · simp [full]
    have sub : cut G S ⊆ D := by
      intro i hi
      exact by_contra fun out => (mem_filter.mp hi).2 (closed i out)
    have big := strong S (nonempty_iff_ne_empty.mpr empty) full
    rw [boundary_card] at big
    exact (Nat.not_lt.mpr ((card_le_card sub).trans small) big).elim
  · intro ok S occupied proper
    rw [boundary_card]
    by_contra! small
    have closed : Closed G (cut G S) S := by
      intro i hi
      by_contra cross
      exact hi (mem_filter.mpr ⟨mem_univ _,cross⟩)
    obtain ⟨v,hv⟩ := occupied
    have same := (working_iff _ _).mp (ok _ (by omega)) S closed
    exact proper (eq_univ_of_forall fun w => (same v w).mp hv)

theorem exactly_three {G : Net V E} (strong : Strong G)
    (nv : Fintype.card V = 10) (ne : Fintype.card E = 15) (v : V) : degree G v = 3 := by
  have low (u : V) : 3 ≤ degree G u := by
    have diff : ({u} : Finset V) ≠ univ := by
      intro h
      have eq := congrArg Finset.card h
      simp [nv] at eq
    apply (strong {u} (singleton_nonempty _) diff).trans
    apply sum_le_sum
    intro i _
    simp only [cost,ends,mem_singleton]
    split_ifs <;> grind
  apply le_antisymm _ (low v)
  by_contra! big
  have lt : (∑ _ : V, 3) < ∑ w, degree G w := sum_lt_sum (fun w _ => low w) ⟨v,mem_univ _,big⟩
  simp [total_degree,nv,ne] at lt

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.strong_iff

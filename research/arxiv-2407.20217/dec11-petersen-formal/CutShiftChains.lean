import CutShiftOrder

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G H : MultiGraph n m} {i j : Fin m}

def Ordered (H : MultiGraph n m) (bound : ℕ) :=
  ∀ i j, j.val < bound → Previous H i j → Joined H i j

/-- Sweep the labels from left to right. Splicing the next edge onto
its predecessor leaves every previously constructed junction intact. -/
theorem order_prefix (G : MultiGraph n m) (r : Robust G) (k : ℕ) :
    ∃ H : MultiGraph n m, SameStates G H ∧ Ordered H k := by
  induction k with
  | zero => exact ⟨G,fun _ => Iff.rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨H,same,good⟩ := ih
    have rH := same.robust r
    by_cases step : ∃ f e : Fin m, e.val = k ∧ Previous H f e
    · obtain ⟨f,e,ek,before⟩ := step
      obtain ⟨cut⟩ := before.2.1.symm.cut rH
      have change := splice_states cut
      refine ⟨splice H e f, fun S => (same S).trans (change S),?_⟩
      intro i j hj hp
      have old := (change.previous i j).mpr hp
      by_cases now : j=e
      · subst j
        have ie := old.unique before
        subst i
        exact splice_joined cut
      · have lt : j < e := by omega
        exact splice_preserves (good i j (by omega) old)
          (old.1.trans lt).ne.symm lt.ne.symm (old.different rH before lt).symm
    · refine ⟨H,same,?_⟩
      intro i j hj prev
      have ne : j.val ≠ k := fun h => step ⟨i,j,h,prev⟩
      exact good i j (by omega) prev

def Adjacent (G : MultiGraph n m) (i j : Fin m) :=
  i ≠ j ∧ (Joined G i j ∨ Joined G j i)

def SameChain (G : MultiGraph n m) :=
  Relation.ReflTransGen (Adjacent G)

theorem SameChain.symm (path : SameChain G i j) : SameChain G j i := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .head ⟨step.1.symm,step.2.symm⟩ ih

theorem Joined.bond (joined : Joined G i j) (ij : i ≠ j) : Bond G i j := by
  obtain ⟨v,hi,hj,first,second⟩ := joined
  have ne : (G i).2 ≠ v := fun eq => ij (second _ eq)
  let c (x : Fin n) := decide (x = v)
  refine ⟨ij,fun conn => ?_⟩
  have internal : Respects G ((univ.erase i).erase j) c := by
    intro t ht
    have t2 : (G t).2 ≠ v := fun h => (mem_erase.mp ht).1 (second t h)
    have t1 : (G t).1 ≠ v := fun h => (mem_erase.mp (mem_erase.mp ht).2).1 (first t h)
    simp [c,t1,t2]
  have bad := (connected_iff _ _).mp conn c internal (G i).1 (G i).2
  simp [c,hi,ne] at bad

theorem SameChain.eq_or_bond (r : Robust G) (path : SameChain G i j) : i = j ∨ Bond G i j := by
  induction path with
  | refl => exact Or.inl rfl
  | @tail t u _ step ih =>
    have next : Bond G t u := step.2.elim (fun h => h.bond step.1) (fun h => (h.bond step.1.symm).symm)
    by_cases h : i=u
    · exact Or.inl h
    · exact Or.inr (ih.elim (fun eq => eq.symm ▸ next) (fun prev => prev.trans_of_ne r next h))

theorem ordered_lt_chain (r : Robust G) (good : Ordered G m) (lt : i < j) (ij : Bond G i j) :
    SameChain G i j := by
  classical
  suffices go : ∀ k : ℕ, ∀ j : Fin m, j.val < k → i < j → Bond G i j → SameChain G i j from
    go m j j.isLt lt ij
  intro k
  induction k with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro j hj lt ij
    let F := univ.filter (fun t => t < j ∧ Bond G t j)
    have hi : i ∈ F := mem_filter.mpr ⟨mem_univ _,lt,ij⟩
    obtain ⟨f,hf,largest⟩ := exists_max_image F id ⟨i,hi⟩
    have prev : Previous G f j :=
      ⟨(mem_filter.mp hf).2.1,(mem_filter.mp hf).2.2,
        fun t ht pair => largest t (mem_filter.mpr ⟨mem_univ _,ht,pair⟩)⟩
    have edge : Adjacent G f j := ⟨prev.1.ne,Or.inl (good f j j.isLt prev)⟩
    have le : i ≤ f := largest i hi
    rcases le.eq_or_lt with eq | lf
    · subst f
      exact .single edge
    · have smaller := prev.1
      exact (ih f (by omega) lf (ij.trans_of_ne r prev.2.1.symm lf.ne)).tail edge

theorem ordered_iff (r : Robust G) (good : Ordered G m) (i j : Fin m) :
    SameChain G i j ↔ i=j ∨ Bond G i j := by
  refine ⟨SameChain.eq_or_bond r,?_⟩
  rintro (rfl|ij)
  · exact .refl
  rcases lt_or_gt_of_ne ij.1 with lt | gt
  · exact ordered_lt_chain r good lt ij
  · exact (ordered_lt_chain r good gt ij.symm).symm

theorem SameStates.reliability_eq (h : SameStates G H) (p : ℝ) :
    reliability G p = reliability H p := by
  classical
  unfold reliability
  apply sum_congr rfl
  intro S _
  exact if_congr (h S) rfl rfl

/-- Every bridgeless multigraph admits a network with exactly the same
operating states in which each two-edge cut lies along one chain of
degree-two junctions. Every such chain is a series class. -/
theorem normalize (G : MultiGraph n m) (r : Robust G) :
    ∃ H : MultiGraph n m, SameStates G H ∧ Robust H ∧ Ordered H m ∧
      (∀ i j, SameChain H i j ↔ i=j ∨ Bond H i j) ∧
      (∀ p, reliability G p = reliability H p) := by
  obtain ⟨H,h,good⟩ := order_prefix G r m
  exact ⟨H,h,h.robust r,good,ordered_iff (h.robust r) good,h.reliability_eq⟩

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.normalize

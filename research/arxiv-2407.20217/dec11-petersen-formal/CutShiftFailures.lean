import CutShiftCore

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {i j : Fin m}

def Related (G : MultiGraph n m) (i j : Fin m) := i = j ∨ Bond G i j

theorem Related.symm (h : Related G i j) : Related G j i :=
  h.imp Eq.symm Bond.symm

theorem Related.trans {k : Fin m} (r : Robust G) (a : Related G i j) (b : Related G j k) :
    Related G i k := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact Or.inr a
  by_cases eq : i=k
  · exact Or.inl eq
  · exact Or.inr (a.trans_of_ne r b eq)

noncomputable def leader (r : Robust G) (i : Fin m) : Fin m :=
  Classical.choose (exists_root r i)

theorem leader_root (r : Robust G) (i : Fin m) : leader r i ∈ roots G :=
  (Classical.choose_spec (exists_root r i)).1

theorem leader_related (r : Robust G) (i : Fin m) : Related G (leader r i) i :=
  (Classical.choose_spec (exists_root r i)).2

theorem leader_fixed (r : Robust G) (hi : i ∈ roots G) : leader r i = i :=
  (leader_related r i).resolve_right (distinct_classes (leader_root r i) hi)

theorem leader_iff (r : Robust G) : leader r i = leader r j ↔ Related G i j := by
  constructor
  · intro same
    have hj := leader_related r j
    rw [← same] at hj
    exact (leader_related r i).symm.trans r hj
  · intro same
    have both := ((leader_related r i).trans r same).trans r (leader_related r j).symm
    exact both.resolve_right (distinct_classes (leader_root r i) (leader_root r j))

theorem replace_failure {T : Finset (Fin m)} (cut : PairCut G i j)
    (hi : i ∉ T) (hj : j ∉ T) :
    ConnectedWith G (insert i T)ᶜ ↔ ConnectedWith G (insert j T)ᶜ := by
  let S := (insert i (insert j T))ᶜ
  have swap := crossing_iff cut (S:=S) (by simp [S]) (by simp [S])
  have a : insert i S = (insert j T)ᶜ := by
    ext t
    by_cases ti : t=i
    · subst t
      simp [S,cut.distinct,hi]
    · simp [S,ti]
  have b : insert j S = (insert i T)ᶜ := by
    ext t
    by_cases tj : t=j
    · subst t
      simp [S,cut.distinct.symm,hj]
    · simp [S,tj]
  rw [a,b] at swap
  exact swap.symm

theorem single_failure (r : Robust G) (D : Finset (Fin m)) (conn : ConnectedWith G Dᶜ) :
    Set.InjOn (leader r) ↑D := by
  intro i hi j hj same
  rcases (leader_iff r).mp same with eq|pair
  · exact eq
  obtain ⟨cut⟩ := pair.cut r
  exact (cannot_drop_both cut (fun h => mem_compl.mp h hi) (fun h => mem_compl.mp h hj) conn).elim

private theorem project_aux (r : Robust G) (D : Finset (Fin m)) (inj : Set.InjOn (leader r) ↑D)
    (P : Finset (Fin m)) (sub : P ⊆ roots G) (sep : ∀ i ∈ D, leader r i ∉ P) :
    ConnectedWith G (D ∪ P)ᶜ ↔ ConnectedWith G (D.image (leader r) ∪ P)ᶜ := by
  induction D using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i D hi ih =>
    have li := leader_root r i
    have lp := sep i (mem_insert_self _ _)
    have ip : i ∉ P := by
      intro h
      exact lp ((leader_fixed r (sub h)).symm ▸ h)
    have ld : leader r i ∉ D := by
      intro h
      have same : leader r i = i :=
        inj (mem_insert_of_mem h) (mem_insert_self _ _) (leader_fixed r li)
      exact hi (same ▸ h)
    have replace : ConnectedWith G (insert i (D ∪ P))ᶜ ↔
        ConnectedWith G (insert (leader r i) (D ∪ P))ᶜ := by
      rcases leader_related r i with eq|pair
      · rw [eq]
      obtain ⟨cut⟩ := pair.symm.cut r
      exact replace_failure cut (by simp [hi,ip]) (by simp [ld,lp])
    have rest : Set.InjOn (leader r) ↑D :=
      fun _ ha _ hb => inj (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    have sep' : ∀ j ∈ D, leader r j ∉ insert (leader r i) P := by
      intro j hj hj'
      rcases mem_insert.mp hj' with eq|h
      · have ji : j=i := inj (mem_insert_of_mem hj) (mem_insert_self _ _) eq
        exact hi (ji ▸ hj)
      · exact sep j (mem_insert_of_mem hj) h
    have pass := ih rest (insert (leader r i) P) (insert_subset li sub) sep'
    rw [union_insert,union_insert] at pass
    rw [insert_union,image_insert,insert_union]
    exact replace.trans pass

/-- Move every physical failure onto its representative. Two failures
in the same series class always disconnect the network. -/
theorem project_failures (r : Robust G) (D : Finset (Fin m)) :
    ConnectedWith G Dᶜ ↔ Set.InjOn (leader r) ↑D ∧
      ConnectedWith G (D.image (leader r))ᶜ := by
  have eq (inj : Set.InjOn (leader r) ↑D) :
      ConnectedWith G Dᶜ ↔ ConnectedWith G (D.image (leader r))ᶜ := by
    simpa using project_aux r D inj ∅ (empty_subset _) (by simp)
  constructor
  · intro conn
    have inj := single_failure r D conn
    exact ⟨inj,(eq inj).mp conn⟩
  · exact fun h => (eq h.1).mpr h.2

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.project_failures

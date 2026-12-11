import NetworkStatement

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ} {G : MultiGraph n m} {S T : Finset (Fin m)}

abbrev Path (G : MultiGraph n m) (S : Finset (Fin m)) :=
  Relation.ReflTransGen (fun x y => ∃ i ∈ S, Endpoints (G i) x y)

theorem backwards {x y} (h : Path G S x y) : Path G S y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    exact (Relation.ReflTransGen.single ⟨i,hi,ends.elim Or.inr Or.inl⟩).trans ih

theorem extend_path {a b} (sub : S ⊆ T) (h : Path G S a b) : Path G T a b := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    exact ih.tail ⟨i,sub hi,ends⟩

theorem extend_connected (sub : S ⊆ T) (h : ConnectedWith G S) : ConnectedWith G T :=
  fun a b => extend_path sub (h a b)

private theorem crossing (conn : ConnectedWith G S) (A : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) (proper : A ≠ univ) :
    ∃ u ∈ A, ∃ v ∉ A, ∃ i ∈ S, Endpoints (G i) u v := by
  by_contra! closed
  apply proper
  apply eq_univ_of_forall
  intro b
  have h := conn a b
  induction h with
  | refl => exact ha
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    by_contra hv
    exact closed _ ih _ hv i hi ends

/-- Grow a connected set one terminal at a time, keeping only the link by
which each new terminal was reached. Loops and repeated endpoints are allowed. -/
theorem spanning_links (root : Fin n) (conn : ConnectedWith G S) :
    ∃ T ⊆ S, ConnectedWith G T ∧ T.card + 1 ≤ n := by
  classical
  suffices ∀ fuel (A : Finset (Fin n)) (B : Finset (Fin m)), n ≤ A.card + fuel →
      root ∈ A → B ⊆ S → B.card+1 ≤ A.card → (∀ v ∈ A, Path G B root v) →
      ∃ T ⊆ S, ConnectedWith G T ∧ T.card + 1 ≤ n by
    apply this n {root} ∅ (by simp) (by simp) (empty_subset _) (by simp)
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact .refl
  intro fuel
  induction fuel with
  | zero =>
    intro A B size _ sub budget reach
    have eq : A = univ := eq_of_subset_of_card_le (subset_univ A) (by simpa using size)
    subst A
    exact ⟨B,sub,fun x y => (backwards (reach x (mem_univ _))).trans (reach y (mem_univ _)),
      by simpa using budget⟩
  | succ fuel ih =>
    intro A B size hr sub budget reach
    by_cases full : A = univ
    · subst A
      exact ⟨B,sub,fun x y => (backwards (reach x (mem_univ _))).trans (reach y (mem_univ _)),
        by simpa using budget⟩
    obtain ⟨u,hu,v,hv,i,hi,ends⟩ := crossing conn A root hr full
    refine ih (insert v A) (insert i B) ?_ (mem_insert_of_mem hr) (insert_subset hi sub) ?_ ?_
    · rw [card_insert_of_notMem hv]; omega
    · rw [card_insert_of_notMem hv]
      have upper := card_insert_le i B
      omega
    · intro w hw
      rcases mem_insert.mp hw with rfl|old
      · exact (extend_path (subset_insert i B) (reach u hu)).tail ⟨i,mem_insert_self _ _,ends⟩
      · exact extend_path (subset_insert i B) (reach w old)

/-- At least one labeled link is redundant even at the minimal cyclic budget. -/
theorem spare_link (hn : 0 < n) (budget : n ≤ m) (conn : ConnectedWith G univ) :
    ∃ i, ConnectedWith G (univ.erase i) := by
  obtain ⟨T,_,works,small⟩ := spanning_links ⟨0,hn⟩ conn
  have spare : ∃ i : Fin m, i ∉ T := by
    by_contra! all
    have card : T.card = m := by rw [eq_univ_of_forall all]; simp
    omega
  obtain ⟨i,hi⟩ := spare
  refine ⟨i,extend_connected ?_ works⟩
  intro j hj
  exact mem_erase.mpr ⟨fun h => hi (h ▸ hj),mem_univ _⟩

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.spare_link

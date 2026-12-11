import CutShiftComponents

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {i j : Fin m}

/-- Keep just the least label in each series class, including singletons. -/
noncomputable def roots (G : MultiGraph n m) : Finset (Fin m) := by
  classical
  exact univ.filter (fun e => ∀ f, f < e → ¬ Bond G f e)

theorem mem_roots : i ∈ roots G ↔ ∀ f, f < i → ¬ Bond G f i := by
  classical
  simp [roots]

theorem distinct_classes (hi : i ∈ roots G) (hj : j ∈ roots G) : ¬Bond G i j := by
  intro pair
  rcases lt_or_gt_of_ne pair.1 with lt|gt
  · exact mem_roots.mp hj i lt pair
  · exact mem_roots.mp hi j gt pair.symm

theorem exists_root (r : Robust G) (i : Fin m) :
    ∃ f ∈ roots G, f=i ∨ Bond G f i := by
  classical
  let F := univ.filter (fun t => t=i ∨ Bond G t i)
  have hi : i ∈ F := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  obtain ⟨f,hf,least⟩ := exists_min_image F id ⟨i,hi⟩
  have same := (mem_filter.mp hf).2
  refine ⟨f,mem_roots.mpr ?_,same⟩
  intro t lt tf
  apply lt.not_ge
  apply least t
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases ne : t=i
  · exact Or.inl ne
  · exact Or.inr (same.elim (fun eq => eq ▸ tf) (fun pair => tf.trans_of_ne r pair ne))

theorem discarded_forest (r : Robust G) : Forest G (roots G)ᶜ := by
  intro e he path
  obtain ⟨f,hf,eq|pair⟩ := exists_root r e
  · exact mem_compl.mp he (eq ▸ hf)
  obtain ⟨cut⟩ := pair.cut r
  apply cut.second
  apply invariant cut.side _ path
  intro i hi
  have h := mem_erase.mp hi
  exact cut.internal i (fun eq => mem_compl.mp h.2 (eq.symm ▸ hf)) h.1

/-- With discarded links contracted, deleting any two remaining labels
keeps every terminal connected. Allow repeated indices for a single failure. -/
theorem roots_survive_two (r : Robust G) (hi : i ∈ roots G) (hj : j ∈ roots G) :
    ConnectedWith G ((univ.erase i).erase j) := by
  by_cases eq : i=j
  · subst j
    simpa using r i
  · exact by_contra fun bad => distinct_classes hi hj ⟨eq,bad⟩

noncomputable def Incidences (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  (roots G).filter (fun i => tag (G i).1 = v ∨ tag (G i).2 = v)

theorem escape {tag : Fin n → Fin n} {S : Finset (Fin m)} {v : Fin n}
    (fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2)
    (hv : v ∈ univ.image tag) (many : 1 < (univ.image tag).card)
    (conn : ConnectedWith G S) : ∃ i ∈ S, i ∈ Incidences G tag v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  let c (y : Fin n) := decide (tag y = tag x)
  by_contra! blocked
  have internal : Respects G S c := by
    intro i hi
    by_cases root : i ∈ roots G
    · have bad := blocked i hi
      simp [Incidences,root] at bad
      simp [c,bad.1,bad.2]
    · unfold c
      rw [fixed i (mem_compl.mpr root)]
  have joined := (connected_iff _ _).mp conn c internal
  have small : univ.image tag ⊆ {tag x} := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simpa [c] using joined y x
  exact many.not_ge (by simpa using card_le_card small)

theorem three_incident {tag : Fin n → Fin n} {v : Fin n} (r : Robust G)
    (positive : 0 < m) (fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2)
    (hv : v ∈ univ.image tag) (many : 1 < (univ.image tag).card) :
    3 ≤ (Incidences G tag v).card := by
  obtain ⟨i,_,hi⟩ := escape fixed hv many (r ⟨0,positive⟩)
  obtain ⟨j,hj',hj⟩ := escape fixed hv many (r i)
  have ji := (mem_erase.mp hj').1
  have two := roots_survive_two r (mem_filter.mp hi).1 (mem_filter.mp hj).1
  obtain ⟨k,hk',hk⟩ := escape fixed hv many two
  have kj := (mem_erase.mp hk').1
  have ki := (mem_erase.mp (mem_erase.mp hk').2).1
  have sub : ({k,j,i} : Finset (Fin m)) ⊆ Incidences G tag v := by
    exact insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hi))
  simpa [kj,ki,ji] using card_le_card sub

theorem incidence_bound (G : MultiGraph n m) (tag : Fin n → Fin n) :
    ∑ v ∈ univ.image tag, (Incidences G tag v).card ≤ 2 * (roots G).card := by
  let V := univ.image tag
  calc
    _ = ∑ v ∈ V, ∑ i ∈ roots G, if tag (G i).1 = v ∨ tag (G i).2 = v then 1 else 0 := by
      simp only [V,Incidences,sum_boole,Nat.cast_id]
    _ = ∑ i ∈ roots G, ∑ v ∈ V, if tag (G i).1 = v ∨ tag (G i).2 = v then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _i ∈ roots G, 2 := by
      apply sum_le_sum
      intro i _
      simp only [sum_boole,Nat.cast_id]
      have sub : V.filter (fun v => tag (G i).1 = v ∨ tag (G i).2 = v) ⊆
          {tag (G i).1,tag (G i).2} := by
        intro v hv
        exact mem_insert.mpr ((mem_filter.mp hv).2.imp Eq.symm (fun h => mem_singleton.mpr h.symm))
      apply (card_le_card sub).trans
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

/-- At surplus five, the resulting contracted graph needs at most ten
vertices and fifteen edges, even for networks containing loops. -/
theorem core_bound (r : Robust G) (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b) ∧
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 := by
  obtain ⟨tag,rel,size⟩ := component_labels (discarded_forest r)
  have small : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
  rw [card_compl,Fintype.card_fin] at size
  have eq : (roots G).card = (univ.image tag).card + 5 := by omega
  refine ⟨tag,rel,eq,?_⟩
  by_cases many : 1 < (univ.image tag).card
  · have fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2 :=
      fun i hi => (rel _ _).mpr (one_link hi)
    have bound : 3 * (univ.image tag).card ≤ 2 * (roots G).card := by
      calc
        _ = ∑ _v ∈ univ.image tag, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ univ.image tag, (Incidences G tag v).card :=
          sum_le_sum (fun _ hv => three_incident r (by omega) fixed hv many)
        _ ≤ _ := incidence_bound G tag
    omega
  · omega

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.core_bound

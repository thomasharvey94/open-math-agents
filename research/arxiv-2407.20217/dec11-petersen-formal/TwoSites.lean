import ContractSmall

namespace OMA.S_arxiv_2407_20217.TwoSites

private theorem ends_of_distinct : ∀ (x : Fin 2 × Fin 2) (a b : Fin 2),
    x.1 ≠ x.2 → a ≠ b → Endpoints x a b := by
  unfold Endpoints
  decide

/-- Two sites are connected exactly when at least one surviving link crosses between them. -/
theorem connected_iff_crossing {m : ℕ} (G : MultiGraph 2 m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ∃ i ∈ S, (G i).1 ≠ (G i).2 := by
  constructor
  · intro h
    by_contra! none
    have same {a b : Fin 2}
        (p : Relation.ReflTransGen (fun x y => ∃ i ∈ S, Endpoints (G i) x y) a b) :
        a = b := by
      induction p with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨i,hi,orientation⟩ := step
        have eq := none i hi
        rcases orientation with forward | backward
        · rw [forward] at eq
          exact ih.trans eq
        · rw [backward] at eq
          exact ih.trans eq.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (same (h 0 1))
  · rintro ⟨i,hi,cross⟩ a b
    by_cases hab : a = b
    · subst b
      exact .refl
    · exact .single ⟨i,hi,ends_of_distinct _ a b cross hab⟩

/-- A single surviving loop witnesses strict improvement at every interior probability. -/
theorem reliability_lt_all_crossing {m : ℕ} (G H : MultiGraph 2 m) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1) (all : ∀ i, (H i).1 ≠ (H i).2)
    (j : Fin m) (loop : (G j).1 = (G j).2) :
    reliability G p < reliability H p := by
  classical
  have mono (S : Finset (Fin m)) (h : ConnectedWith G S) : ConnectedWith H S := by
    obtain ⟨i,hi,-⟩ := (connected_iff_crossing G S).mp h
    exact (connected_iff_crossing H S).mpr ⟨i,hi,all i⟩
  have bad : ¬ ConnectedWith G {j} := by
    rw [connected_iff_crossing]
    rintro ⟨i,hi,hne⟩
    exact hne ((Finset.mem_singleton.mp hi) ▸ loop)
  have good : ConnectedWith H {j} :=
    (connected_iff_crossing H _).mpr ⟨j,Finset.mem_singleton_self _,all j⟩
  have hright : 0 < 1-p := sub_pos.mpr hp'
  unfold reliability
  apply Finset.sum_lt_sum
  · intro S _
    by_cases h : ConnectedWith G S
    · rw [if_pos h,if_pos (mono S h)]
    · rw [if_neg h]
      split <;> positivity
  · refine ⟨{j},by simp,?_⟩
    rw [if_neg bad,if_pos good]
    positivity

theorem balanced_of_all_crossing {m : ℕ} {G H : MultiGraph 2 m}
    (hH : BalancedWeakSubdivision H) (hcH : ∀ i, (H i).1 ≠ (H i).2)
    (hcG : ∀ i, (G i).1 ≠ (G i).2) : BalancedWeakSubdivision G := by
  obtain ⟨length,v,edge,bal,forest,onto,ident,inc⟩ := hH
  refine ⟨length,v,edge,bal,forest,onto,ident,?_⟩
  intro j
  apply ends_of_distinct _ _ _ (hcG _)
  intro eq
  have h := hcH (edge j)
  rcases inc j with forward | backward
  · rw [forward] at h
    exact h eq
  · rw [backward] at h
    exact h eq.symm

/-- With at least one available link, every optimum consists entirely of parallel links. -/
theorem optimal_all_crossing {m : ℕ} [NeZero m] (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (G : MultiGraph 2 m) (best : ∀ H : MultiGraph 2 m, ConnectedWith H Finset.univ →
      reliability H p ≤ reliability G p) : ∀ i, (G i).1 ≠ (G i).2 := by
  let H : MultiGraph 2 m := fun _ => (0,1)
  have cross (i : Fin m) : (H i).1 ≠ (H i).2 := by decide
  have connected : ConnectedWith H Finset.univ :=
    (connected_iff_crossing H _).mpr ⟨0, Finset.mem_univ _, cross 0⟩
  intro j loop
  exact (best H connected).not_gt (reliability_lt_all_crossing G H p hp hp' cross j loop)

/-- Any all-parallel layout attains the optimum; arms may be labeled and oriented arbitrarily. -/
theorem optimal_iff_all_crossing {m : ℕ} [NeZero m] (p : ℝ) (hp : 0 < p)
    (hp' : p < 1) (G : MultiGraph 2 m) :
    (∀ H : MultiGraph 2 m, ConnectedWith H Finset.univ →
      reliability H p ≤ reliability G p) ↔ ∀ i, (G i).1 ≠ (G i).2 := by
  classical
  refine ⟨optimal_all_crossing p hp hp' G,?_⟩
  intro all H _
  unfold reliability
  apply Finset.sum_le_sum
  intro S _
  by_cases h : ConnectedWith H S
  · obtain ⟨i,hi,-⟩ := (connected_iff_crossing H S).mp h
    rw [if_pos h, if_pos ((connected_iff_crossing G S).mpr ⟨i,hi,all i⟩)]
  · rw [if_neg h]
    have : 0 < 1-p := sub_pos.mpr hp'
    split <;> positivity

/-- The complete n = 2 specialization of the upstream Petersen theorem. -/
theorem two_terminal : ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph 2 (2+5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph 2 (2+5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) → BalancedWeakSubdivision G := by
  intro p hp hp' G _ best
  obtain ⟨H,cert,cross⟩ := ForestContractions.Small.two_terminal_candidate
  exact balanced_of_all_crossing cert cross (optimal_all_crossing p hp hp' G best)

end OMA.S_arxiv_2407_20217.TwoSites

#print axioms OMA.S_arxiv_2407_20217.TwoSites.two_terminal
#print axioms OMA.S_arxiv_2407_20217.TwoSites.optimal_iff_all_crossing

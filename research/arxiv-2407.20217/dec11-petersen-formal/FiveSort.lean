import FiveCandidate
import ThreeSites

namespace OMA.S_arxiv_2407_20217.MultiGraphRelabel

theorem survivorCount_eq {n m n' m' : ℕ} {G : MultiGraph n m} {H : MultiGraph n' m'}
    (r : MultiGraphRelabel G H) (k : ℕ) : ThreeSites.count G k = ThreeSites.count H k := by
  classical
  unfold ThreeSites.count
  apply Finset.card_bij (fun S _ => S.map r.edge.toEmbedding)
  · intro S hs
    obtain ⟨size,conn⟩ := Finset.mem_filter.mp hs
    have hk := (Finset.mem_powersetCard.mp size).2
    exact Finset.mem_filter.mpr ⟨by simp [hk],(r.connectedWith_iff S).mp conn⟩
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T ht
    obtain ⟨size,conn⟩ := Finset.mem_filter.mp ht
    have hk := (Finset.mem_powersetCard.mp size).2
    let S := T.map r.edge.symm.toEmbedding
    have eq : S.map r.edge.toEmbedding = T := by ext i; simp [S]
    refine ⟨S,Finset.mem_filter.mpr ⟨by simp [S,hk],(r.connectedWith_iff S).mpr ?_⟩,eq⟩
    rwa [eq]

end OMA.S_arxiv_2407_20217.MultiGraphRelabel

namespace OMA.S_arxiv_2407_20217.FiveSites

open MultiGraphRelabel

private def mark (p : Fin 5 × Fin 5) (a b : Fin 5) : ℕ :=
  if p=(a,b) ∨ p=(b,a) then 1 else 0

private theorem mark_sum : ∀ p : Fin 5 × Fin 5, (∑ a, ∑ b, mark p a b) ≤ 2 := by decide

private theorem endpoint_sum (G : MultiGraph 5 10) (a b : Fin 5) :
    endpointCount G a b = ∑ i, mark (G i) a b := by
  classical
  calc
    endpointCount G a b = ∑ i, (if Endpoints (G i) a b then 1 else 0 : ℕ) := by
      unfold endpointCount
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : Endpoints (G i) a b
      · have h' : G i = (a,b) ∨ G i = (b,a) := h
        simp [mark,h,h']
      · have h' : ¬ (G i = (a,b) ∨ G i = (b,a)) := h
        simp [mark,h,h']

/-- Even counting a loop once in its endpoint row, some site has row sum at most four. -/
theorem small_row (G : MultiGraph 5 10) : ∃ a, (∑ b, endpointCount G a b) ≤ 4 := by
  have total : (∑ a, ∑ b, endpointCount G a b) ≤ 20 := by
    simp_rw [endpoint_sum]
    have swap (a : Fin 5) : (∑ b, ∑ i, mark (G i) a b) = ∑ i, ∑ b, mark (G i) a b := Finset.sum_comm
    simp_rw [swap]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin 10, 2 := Finset.sum_le_sum (fun i _ => mark_sum (G i))
      _ = _ := by decide
  by_contra! h
  have : (∑ _ : Fin 5, 5) ≤ ∑ a, ∑ b, endpointCount G a b :=
    Finset.sum_le_sum (fun i _ => h i)
  have bound : (∑ _ : Fin 5, 5) = 25 := by decide
  omega

private def relabelVertices (G : MultiGraph 5 10) (v : Equiv.Perm (Fin 5)) : MultiGraph 5 10 :=
  fun i => (v.symm (G i).1,v.symm (G i).2)

private theorem relabel_counts (G : MultiGraph 5 10) (v : Equiv.Perm (Fin 5)) (a b : Fin 5) :
    endpointCount (relabelVertices G v) a b = endpointCount G (v a) (v b) := by
  classical
  unfold endpointCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h : G i with ⟨x,y⟩
  simp [relabelVertices,h,Endpoints,Equiv.symm_apply_eq]

/-- Reindex the five vertices so that vertex zero has at most four incident non-loop
links and its four neighbor multiplicities are in nondecreasing order. Physical labels are unchanged. -/
theorem sorted_low_degree (G : MultiGraph 5 10) :
    ∃ H : MultiGraph 5 10, Nonempty (MultiGraphRelabel G H) ∧
      Monotone (fun i : Fin 4 => endpointCount H 0 i.succ) ∧
      (∑ i : Fin 4, endpointCount H 0 i.succ) ≤ 4 := by
  classical
  obtain ⟨r,small⟩ := small_row G
  let first : Equiv.Perm (Fin 5) := Equiv.swap 0 r
  let f (i : Fin 4) := endpointCount G r (first i.succ)
  let s := Tuple.sort f
  let lifted := (finSuccEquiv 4).trans (s.optionCongr.trans (finSuccEquiv 4).symm)
  let v := lifted.trans first
  let H := relabelVertices G v
  have zero : v 0 = r := by simp [v,lifted,first]
  have succ (i : Fin 4) : v i.succ = first (s i).succ := by simp [v,lifted]
  have row (i : Fin 5) : endpointCount H 0 i = endpointCount G r (v i) := by
    rw [relabel_counts,zero]
  have sort : Monotone (fun i : Fin 4 => endpointCount H 0 i.succ) := by
    intro i j le
    change endpointCount H 0 i.succ ≤ endpointCount H 0 j.succ
    rw [row,row,succ,succ]
    exact Tuple.monotone_sort f le
  refine ⟨H,⟨MultiGraphRelabel.ofEndpoints v.symm (Equiv.refl _) (fun _ => Or.inl rfl)⟩,sort,?_⟩
  have full : (∑ i, endpointCount H 0 i) ≤ 4 := by
    simp_rw [row]
    rw [Equiv.sum_comp v]
    exact small
  rw [Fin.sum_univ_succ] at full
  omega

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.sorted_low_degree

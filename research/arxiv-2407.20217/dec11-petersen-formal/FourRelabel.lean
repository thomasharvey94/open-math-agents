import FourTypes

namespace OMA.S_arxiv_2407_20217.FourSites

/-- The permutations send each possible doubled Hamilton path to 0−1−2−3. -/
private def pathMap : Fin 12 → Fin 4 → Fin 4 :=
  ![![1,2,3,0],![1,3,2,0],![1,2,0,3],![1,3,0,2],![0,2,1,3],![0,2,3,1],![1,0,2,3],![1,0,3,2],![0,1,2,3],![0,3,2,1],![0,1,3,2],![0,3,1,2]]

private theorem map_bijective (j : Fin 12) : Function.Bijective (pathMap j) := by
  revert j
  decide

private theorem map_count : ∀ (j : Fin 12) (a b : Fin 4),
    refCount (pathMap j a) (pathMap j b) =
      if a = b then 0 else 1 + if (doubleMask j).testBit (kind (a,b)).val then 1 else 0 := by
  decide

private theorem kind_computes : ∀ (a b : Fin 4), a ≠ b →
    (kind (a,b)).val < 6 ∧ ∀ p : Fin 4 × Fin 4, kind p = kind (a,b) ↔ Endpoints p a b := by
  unfold Endpoints
  decide

private theorem diag_kind : ∀ (a : Fin 4), kind (a,a) = 6 := by decide

theorem pattern_to_shape {G : MultiGraph 4 9} (h : pathPattern (mult G)) : shape G := by
  classical
  obtain ⟨zero,j,counts⟩ := h
  let u := Equiv.ofBijective (pathMap j) (map_bijective j)
  refine ⟨u,?_⟩
  intro a b
  change _ = refCount (pathMap j a) (pathMap j b)
  rw [map_count]
  by_cases eq : a = b
  · subst b
    rw [if_pos rfl]
    unfold MultiGraphRelabel.endpointCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have empty : (Finset.univ.filter (fun i => kind (G i) = 6)) = ∅ :=
      Finset.card_eq_zero.mp zero
    have hk : kind (G i) = 6 := by
      rcases (Finset.mem_filter.mp hi).2 with fwd|rev
      · rw [fwd,diag_kind]
      · rw [rev,diag_kind]
    have mem : i ∈ Finset.univ.filter (fun j => kind (G j) = 6) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  · rw [if_neg eq]
    obtain ⟨hkind,hiff⟩ := kind_computes a b eq
    let e : Fin 6 := ⟨(kind (a,b)).val,hkind⟩
    have cast : e.castSucc = kind (a,b) := Fin.ext rfl
    have hc := counts e
    rw [cast] at hc
    have main : MultiGraphRelabel.endpointCount G a b = mult G (kind (a,b)) := by
      unfold MultiGraphRelabel.endpointCount mult
      congr 1
      ext i
      simp [hiff]
    exact main.trans hc

theorem relabel_of_shape {G H : MultiGraph 4 9} (hg : shape G) (hh : shape H) :
    Nonempty (MultiGraphRelabel G H) := by
  obtain ⟨u,gu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  apply MultiGraphRelabel.of_endpointCounts G H (u.trans v.symm)
  intro a b
  simp [gu,hv]

theorem balanced_of_pattern {G H : MultiGraph 4 9} (pattern : pathPattern (mult G))
    (candidate : shape H) (witness : BalancedWeakSubdivision H) : BalancedWeakSubdivision G :=
  (relabel_of_shape (pattern_to_shape pattern) candidate).elim fun r => r.balancedWeakSubdivision_iff.mpr witness

end OMA.S_arxiv_2407_20217.FourSites

#print axioms OMA.S_arxiv_2407_20217.FourSites.balanced_of_pattern

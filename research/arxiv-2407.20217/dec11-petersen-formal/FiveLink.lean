import FiveSort
import FivePartitions

namespace OMA.S_arxiv_2407_20217.MultiGraphRelabel

theorem endpointCount_eq {n m n' m' : ℕ} {G : MultiGraph n m} {H : MultiGraph n' m'}
    (r : MultiGraphRelabel G H) (a b : Fin n) :
    endpointCount G a b = endpointCount H (r.vertex a) (r.vertex b) := by
  classical
  unfold endpointCount
  apply Finset.card_bij (fun i _ => r.edge i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(r.ends i a b).mp (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact r.edge.injective h
  · intro j hj
    obtain ⟨i,rfl⟩ := r.edge.surjective j
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(r.ends i a b).mpr (Finset.mem_filter.mp hj).2⟩,rfl⟩

end OMA.S_arxiv_2407_20217.MultiGraphRelabel

namespace OMA.S_arxiv_2407_20217.FiveSites

open MultiGraphRelabel

private theorem kind_class : ∀ (a b : Fin 5), a ≠ b →
    (kind (a,b)).val < 10 ∧ ∀ p : Fin 5 × Fin 5, kind p = kind (a,b) ↔ Endpoints p a b := by
  unfold Endpoints
  decide

theorem mult_of_distinct {m : ℕ} (H : MultiGraph 5 m) (a b : Fin 5) (h : a ≠ b) :
    endpointCount H a b = mult H (kind (a,b)) := by
  classical
  unfold endpointCount mult
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ((kind_class a b h).2 (H i)).symm

theorem sorted_mult (G : MultiGraph 5 10) :
    ∃ H : MultiGraph 5 10, Nonempty (MultiGraphRelabel G H) ∧
      mult H 0 ≤ mult H 1 ∧ mult H 1 ≤ mult H 2 ∧ mult H 2 ≤ mult H 3 ∧
      mult H 0 + mult H 1 + mult H 2 + mult H 3 ≤ 4 := by
  obtain ⟨H,r,mono,bound⟩ := sorted_low_degree G
  refine ⟨H,r,?_⟩
  have e1 : endpointCount H 0 1 = mult H 0 := mult_of_distinct _ _ _ (by decide)
  have e2 : endpointCount H 0 2 = mult H 1 := mult_of_distinct _ _ _ (by decide)
  have e3 : endpointCount H 0 3 = mult H 2 := mult_of_distinct _ _ _ (by decide)
  have e4 : endpointCount H 0 4 = mult H 3 := mult_of_distinct _ _ _ (by decide)
  have m1 : endpointCount H 0 1 ≤ endpointCount H 0 2 := mono (show (0 : Fin 4) ≤ 1 by decide)
  have m2 : endpointCount H 0 2 ≤ endpointCount H 0 3 := mono (show (1 : Fin 4) ≤ 2 by decide)
  have m3 : endpointCount H 0 3 ≤ endpointCount H 0 4 := mono (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at bound
  change endpointCount H 0 1 + (endpointCount H 0 2 +
    (endpointCount H 0 3 + endpointCount H 0 4)) ≤ 4 at bound
  omega

theorem complete_of_all_ones {H : MultiGraph 5 10}
    (ones : ∀ e : Fin 10, mult H e.castSucc = 1) (noloops : mult H 10 = 0) : completePattern H := by
  classical
  intro a b
  by_cases eq : a = b
  · subst b
    rw [if_pos rfl]
    unfold endpointCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have diag : ∀ v : Fin 5, kind (v,v) = 10 := by decide
    have kd : kind (H i) = 10 := by
      rcases (Finset.mem_filter.mp hi).2 with fwd|rev
      · rw [fwd,diag]
      · rw [rev,diag]
    have mem : i ∈ Finset.univ.filter (fun j => kind (H j) = 10) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,kd⟩
    have empty : (Finset.univ.filter (fun j => kind (H j) = 10)) = ∅ := Finset.card_eq_zero.mp noloops
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  · rw [if_neg eq,mult_of_distinct _ _ _ eq]
    let e : Fin 10 := ⟨(kind (a,b)).val,(kind_class a b eq).1⟩
    have cast : e.castSucc = kind (a,b) := Fin.ext rfl
    simpa only [cast] using ones e

theorem completePattern_of_relabel {G H : MultiGraph 5 10} (r : MultiGraphRelabel G H)
    (hc : completePattern H) : completePattern G := by
  intro a b
  rw [r.endpointCount_eq,hc]
  simp

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.sorted_mult
#print axioms OMA.S_arxiv_2407_20217.FiveSites.complete_of_all_ones
#print axioms OMA.S_arxiv_2407_20217.FiveSites.completePattern_of_relabel

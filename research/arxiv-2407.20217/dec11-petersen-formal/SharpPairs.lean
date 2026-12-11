import PhysicalPairs
import RareOutages

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset Balance CutShift Network PositiveChains
variable {n m : ℕ} {G : MultiGraph n m}

/-- The sharp benchmark is realized by actual labeled networks at every
terminal budget. Any choice of the longer corridors works for two outages. -/
theorem attain (n : ℕ) (large : 10 ≤ n) :
    ∃ G : MultiGraph n (n+5), ConnectedWith G univ ∧ BalancedWeakSubdivision G ∧
      ((successful G 2).card : ℤ) = target (n+5) ∧ Ideal G := by
  classical
  obtain ⟨x,sumx,bal,eq,_⟩ := fifteen_design (univ : Finset PetersenEdge) (by decide) (n+5)
  have pos (e) : 0 < x e := by
    have h := bal e (mem_univ _)
    dsimp only at h
    omega
  have even (a b) : x a ≤ x b+1 := by
    have h := bal a (mem_univ _)
    have j := bal b (mem_univ _)
    dsimp only at h j
    omega
  let v : RawVertex x ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [card_rawVertex x pos,sumx,Nat.add_sub_cancel])
  let e : NewEdge x ≃ Fin (n+5) := Fintype.equivFinOfCardEq ((card_newEdge x).trans sumx)
  let H := graphOfLabels x v e
  have conn : ConnectedWith H univ := connected_graphOfLabels x pos v e
  have win : ((successful H 2).card : ℤ) = target (n+5) := by
    rw [label_count H e]
    unfold H
    rw [count_connected_failures pos v e]
    have same : deletionCoefficient x 2 = GeneralChains.deletionCoefficient petersenEdge x 2 := by
      unfold deletionCoefficient GeneralChains.deletionCoefficient
      congr 1
    rw [same,GeneralChains.two_coefficient GeneralChains.petersen_tolerates_two]
    exact eq
  exact ⟨H,conn,balanced_graphOfLabels x pos even v e,win,
    (universal_bound conn rfl (by omega)).2.mp win⟩

/-- An optimizer among all physical multigraphs, with exact equality test. -/
theorem best_pair_design (n : ℕ) (large : 10 ≤ n) :
    ∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧ BalancedWeakSubdivision H ∧
      ((successful H 2).card : ℤ) = target (n+5) ∧
      ∀ J : MultiGraph n (n+5), ConnectedWith J univ →
        (successful J 2).card ≤ (successful H 2).card ∧
        ((successful J 2).card = (successful H 2).card ↔ Ideal J) := by
  obtain ⟨H,conn,bal,win,_⟩ := attain n large
  refine ⟨H,conn,bal,win,?_⟩
  intro J h
  have b := universal_bound h rfl (by omega)
  rw [← win] at b
  exact_mod_cast b

end OMA.S_arxiv_2407_20217.PairDesign

#print axioms OMA.S_arxiv_2407_20217.PairDesign.best_pair_design

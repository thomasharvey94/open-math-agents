import ContractSmall
import TriangleRelabel

namespace OMA.S_arxiv_2407_20217.FiveSites

/-- K₅ has exactly one labeled link on each distinct pair, and no loops. -/
def completePattern (G : MultiGraph 5 10) : Prop :=
  ∀ a b, MultiGraphRelabel.endpointCount G a b = if a=b then 0 else 1

theorem connected_of_completePattern {G : MultiGraph 5 10} (h : completePattern G) :
    ConnectedWith G Finset.univ := by
  classical
  intro a b
  by_cases eq : a = b
  · subst b
    exact .refl
  · have one : MultiGraphRelabel.endpointCount G a b = 1 := by simpa [eq] using h a b
    have positive : 0 < (Finset.univ.filter (fun i => Endpoints (G i) a b)).card := by
      change 0 < MultiGraphRelabel.endpointCount G a b
      omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp positive
    exact .single ⟨i,Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

/-- The five-site zero-edge forest of the Petersen graph gives one copy of each
of the ten K₅ links. Edge labels and written edge orientations can be arbitrary. -/
theorem template_complete : completePattern (ForestContractions.Small.template 4) := by
  have counts : ∀ a b : Fin 5, ForestContractions.Small.templateMultiplicity 4 a b =
      if a=b then 0 else 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  intro a b
  exact (ForestContractions.Small.template_endpointCount 4 a b).trans (counts a b)

theorem five_terminal_candidate :
    ∃ H : MultiGraph 5 10, BalancedWeakSubdivision H ∧ ConnectedWith H Finset.univ ∧ completePattern H :=
  ⟨ForestContractions.Small.template 4,ForestContractions.Small.small_witness 4,
    connected_of_completePattern template_complete,template_complete⟩

theorem balanced_of_completePattern {G : MultiGraph 5 10} (h : completePattern G) :
    BalancedWeakSubdivision G := by
  obtain ⟨H,cert,_,hc⟩ := five_terminal_candidate
  obtain ⟨r⟩ := MultiGraphRelabel.of_endpointCounts G H (Equiv.refl (Fin 5)) (fun a b =>
    (h a b).trans (hc a b).symm)
  exact r.balancedWeakSubdivision_iff.mpr cert

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.five_terminal_candidate
#print axioms OMA.S_arxiv_2407_20217.FiveSites.balanced_of_completePattern

import ContractSmall
import FourTypes

namespace OMA.S_arxiv_2407_20217.ForestContractions.Small

/-- At four sites the certified forest gives K₄ with the three edges of a
spanning path doubled. The permutation puts that path in increasing order. -/
theorem four_terminal_candidate :
    ∃ H : MultiGraph 4 9, BalancedWeakSubdivision H ∧ FourSites.shape H := by
  let u : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have table : ∀ a b : Fin 4, templateMultiplicity 3 a b = FourSites.refCount (u a) (u b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨template 3,small_witness 3,u,?_⟩
  intro a b
  exact (template_endpointCount 3 a b).trans (table a b)

end OMA.S_arxiv_2407_20217.ForestContractions.Small

#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.four_terminal_candidate

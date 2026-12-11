import FourOptimal
import FourRelabel
import FourCandidate

namespace OMA.S_arxiv_2407_20217.FourSites

/-- Full four-terminal, nine-link specialization on the upstream graph signature. -/
theorem four_terminal : ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph 4 (4+5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph 4 (4+5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) → BalancedWeakSubdivision G := by
  intro p hp hp' G _ best
  obtain ⟨H,cert,hs⟩ := ForestContractions.Small.four_terminal_candidate
  exact balanced_of_pattern (optimal_pathPattern p hp hp' G best) hs cert

end OMA.S_arxiv_2407_20217.FourSites

#print axioms OMA.S_arxiv_2407_20217.FourSites.four_terminal

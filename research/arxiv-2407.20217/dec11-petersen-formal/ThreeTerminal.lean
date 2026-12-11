import ThreeSites
import TriangleRelabel
import ContractSmall

namespace OMA.S_arxiv_2407_20217.ThreeSites

/-- Full three-terminal specialization of Landgren and Steif's Conjecture 2. -/
theorem three_terminal : ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph 3 (3+5), ConnectedWith G Finset.univ →
      (∀ H : MultiGraph 3 (3+5), ConnectedWith H Finset.univ →
        reliability H p ≤ reliability G p) → BalancedWeakSubdivision G := by
  intro p hp hp' G _ best
  obtain ⟨H,cert,hH⟩ := ForestContractions.Small.three_terminal_candidate
  exact balanced_of_bundleSizes (optimal_bundle_sizes p hp hp' G best) hH cert

end OMA.S_arxiv_2407_20217.ThreeSites

#print axioms OMA.S_arxiv_2407_20217.ThreeSites.three_terminal

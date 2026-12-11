import SharpPairs
import PairThreshold

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset CutShift Network Filter
open scoped Topology

/-- One balanced competitor and one interval work for every non-ideal
network of a given size. In particular this excludes bridges and all
cores with fewer than 15 series classes. -/
theorem universal_rare (n : ℕ) (large : 10 ≤ n) :
    ∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧ BalancedWeakSubdivision H ∧
      Ideal H ∧
      (∀ p : ℝ, 0 < p → p < 1 → tailCost H p < p^4 →
        ∀ G : MultiGraph n (n+5), ConnectedWith G univ → ¬Ideal G →
          reliability G p < reliability H p) ∧
      (∀ᶠ p in 𝓝 (1 : ℝ), 0 < p → p < 1 →
        ∀ G : MultiGraph n (n+5), ConnectedWith G univ → ¬Ideal G →
          reliability G p < reliability H p) := by
  obtain ⟨H,conn,bal,win,ideal⟩ := attain n large
  have compare : ∀ p : ℝ, 0 < p → p < 1 → tailCost H p < p^4 →
      ∀ G : MultiGraph n (n+5), ConnectedWith G univ → ¬Ideal G →
        reliability G p < reliability H p := by
    intro p hp hp' check G ok bad
    obtain ⟨r,_⟩ := ideal
    apply threshold rfl (by omega) r _ hp hp' check
    have b := universal_bound ok rfl (by omega)
    have ne : ((successful G 2).card : ℤ) ≠ target (n+5) := mt b.2.mp bad
    omega
  refine ⟨H,conn,bal,ideal,compare,?_⟩
  filter_upwards [threshold_eventually H] with p pass
  exact fun hp hp' => compare p hp hp' pass

end OMA.S_arxiv_2407_20217.PairDesign

#print axioms OMA.S_arxiv_2407_20217.PairDesign.universal_rare

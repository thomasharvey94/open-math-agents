import ChainConnectivity
import ChainCount
import GroupFailures

namespace OMA.S_arxiv_2407_20217.PositiveChains

open scoped BigOperators
open Operating

/-- A broken set of original corridors is admissible if the other corridors still connect all original vertices. -/
def KernelSurvives (broken : Finset PetersenEdge) : Prop :=
  AllReach (fun x y => ∃ e ∉ broken, Endpoints (petersenEdge e) x y)

/-- The weighted deletion coefficient, with one choice for every physical position in a broken corridor. -/
noncomputable def deletionCoefficient (length : PetersenEdge → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter KernelSurvives,
    ∏ e ∈ S, length e

open Classical in
theorem count_connected_failures {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (k : ℕ) :
    (((Finset.univ : Finset (NewEdge length)).powersetCard k).filter (fun T =>
      ConnectedWith (graphOfLabels length vertex edge) (Finset.univ \ T.map edge.toEmbedding))).card =
        deletionCoefficient length k :=
  ChainCount.count_of_connectivity_iff length k _ KernelSurvives
    (connectedWith_graphOfLabels_iff hpos vertex edge)

/-- Actual all-terminal reliability of the labeled graph, grouped by the number of failed physical links. -/
theorem reliability_graphOfLabels {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (p : ℝ) :
    reliability (graphOfLabels length vertex edge) p =
      ∑ k ∈ Finset.range (m+1), (deletionCoefficient length k : ℝ) * p^(m-k) * (1-p)^k := by
  exact reliability_of_failure_counts _ edge _ (count_connected_failures hpos vertex edge) p

end OMA.S_arxiv_2407_20217.PositiveChains

#print axioms OMA.S_arxiv_2407_20217.PositiveChains.count_connected_failures
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.reliability_graphOfLabels

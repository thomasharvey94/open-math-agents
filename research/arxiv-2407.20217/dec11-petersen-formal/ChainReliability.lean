import ChainConnectivity
import ChainCount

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
  classical
  let G := graphOfLabels length vertex edge
  let live (T : Finset (NewEdge length)) : Finset (Fin m) := Finset.univ \ T.map edge.toEmbedding
  let good (T : Finset (NewEdge length)) := ConnectedWith G (live T)
  let weight (k : ℕ) := p^(m-k) * (1-p)^k
  have total : Fintype.card (NewEdge length) = m := by simpa using Fintype.card_congr edge
  have cardLive (T) : (live T).card = m-T.card := by
    simp [live,Finset.card_sdiff_of_subset]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (NewEdge length)).powerset,
          if good T then weight T.card else 0 := by
      unfold reliability
      symm
      apply Finset.sum_bij (fun T _ => live T)
      · intro T _
        simp
      · intro T _ U _ eq
        change (T.map edge.toEmbedding)ᶜ = (U.map edge.toEmbedding)ᶜ at eq
        exact Finset.map_injective _ (compl_injective eq)
      · intro S _
        refine ⟨Sᶜ.map edge.symm.toEmbedding, by simp, ?_⟩
        change ((Sᶜ.map edge.symm.toEmbedding).map edge.toEmbedding)ᶜ = S
        have pair : (Sᶜ.map edge.symm.toEmbedding).map edge.toEmbedding = Sᶜ := by
          ext x
          simp
        rw [pair, compl_compl]
      · intro T _
        have bound : T.card ≤ m := (Finset.card_le_univ T).trans_eq total
        have cancel : m - (m-T.card) = T.card := by omega
        change (if good T then weight T.card else 0) =
          (if good T then p^(live T).card * (1-p)^(m-(live T).card) else 0)
        rw [cardLive, cancel]
    _ = _ := by
      rw [Finset.sum_powerset _ (fun T => if good T then weight T.card else 0)]
      rw [Finset.card_univ, total]
      apply Finset.sum_congr rfl
      intro k _
      let F := (Finset.univ : Finset (NewEdge length)).powersetCard k
      calc
        _ = ∑ T ∈ F, if good T then weight k else 0 := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2]
        _ = ((F.filter good).card : ℝ) * weight k := by
          rw [← Finset.sum_filter]
          simp
        _ = _ := by
          have h : (F.filter good).card = deletionCoefficient length k :=
            count_connected_failures hpos vertex edge k
          rw [h]
          simp only [weight, mul_assoc]

end OMA.S_arxiv_2407_20217.PositiveChains

#print axioms OMA.S_arxiv_2407_20217.PositiveChains.count_connected_failures
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.reliability_graphOfLabels

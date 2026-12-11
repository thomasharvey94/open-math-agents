import NetworkStatement

namespace OMA.S_arxiv_2407_20217

open Classical in
/-- Regroup the original reliability definition by failed physical labels. The
hypothesis counts connected outcomes of each size and is independent of p. -/
theorem reliability_of_failure_counts {E : Type*} [Fintype E] [DecidableEq E] {n m : ℕ}
    (G : MultiGraph n m) (edge : E ≃ Fin m) (coeff : ℕ → ℕ)
    (counts : ∀ k, (((Finset.univ : Finset E).powersetCard k).filter
      (fun T => ConnectedWith G (Finset.univ \ T.map edge.toEmbedding))).card = coeff k)
    (p : ℝ) : reliability G p = ∑ k ∈ Finset.range (m+1),
      (coeff k : ℝ) * p^(m-k) * (1-p)^k := by
  classical
  let live (T : Finset (E)) : Finset (Fin m) := Finset.univ \ T.map edge.toEmbedding
  let good (T : Finset (E)) := ConnectedWith G (live T)
  let weight (k : ℕ) := p^(m-k) * (1-p)^k
  have total : Fintype.card (E) = m := by simpa using Fintype.card_congr edge
  have cardLive (T) : (live T).card = m-T.card := by
    simp [live,Finset.card_sdiff_of_subset]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (E)).powerset,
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
      let F := (Finset.univ : Finset (E)).powersetCard k
      calc
        _ = ∑ T ∈ F, if good T then weight k else 0 := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2]
        _ = ((F.filter good).card : ℝ) * weight k := by
          rw [← Finset.sum_filter]
          simp
        _ = _ := by
          have h : (F.filter good).card = coeff k :=
            by apply counts
          rw [h]
          simp only [weight, mul_assoc]

end OMA.S_arxiv_2407_20217

import WeakPadding
import RankSix

namespace OMA.S_arxiv_2407_20217.WeakChains
open PositiveChains

variable {n m : ℕ} (G : MultiGraph n m) (l : PetersenEdge → ℕ)
    (v : RawVertex l → Fin n) (edge : NewEdge l ≃ Fin m) (onto : Function.Surjective v)
    (kernel : ∀ x y, v x = v y ↔ x = y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧
      ConnectedByZeroEdges l none a b)
    (ends : ∀ j, Endpoints (G (edge j)) (v (segment j).1) (v (segment j).2))

include onto kernel ends in
open Classical in
theorem count_weak_failures (k : ℕ) :
    (((Finset.univ : Finset (NewEdge l)).powersetCard k).filter (fun T =>
      ConnectedWith G (Finset.univ \ T.map edge.toEmbedding))).card = deletionCoefficient l k := by
  apply ChainCount.count_of_connectivity_iff l k _ KernelSurvives
  intro T
  have active : Tᶜ.map edge.toEmbedding = Finset.univ \ T.map edge.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := edge.surjective i
    simp
  rw [← active, connectedWith_iff_raw G l v edge onto kernel ends]
  exact weak_failure_criterion T

include onto kernel ends in
/-- Reliability of an actual network with any mixture of retained and contracted
Petersen corridors, summed over the only seven possible deletion degrees. -/
theorem weak_reliability_seven (hm : 6 ≤ m) (p : ℝ) :
    reliability G p = ∑ k ∈ Finset.range 7, (deletionCoefficient l k : ℝ) * p^(m-k) * (1-p)^k := by
  rw [reliability_of_failure_counts G edge _ (count_weak_failures G l v edge onto kernel ends) p]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ h
  have hk : 6 < k := by simp only [Finset.mem_range] at h; omega
  simp [deletionCoefficient_eq_zero hk]

/-- Any upstream balanced weak subdivision admits one vector of corridor lengths
that gives its reliability for every survival parameter, including contractions. -/
theorem polynomial_of_balanced {n m : ℕ} {G : MultiGraph n m}
    (balanced : BalancedWeakSubdivision G) (hm : 6 ≤ m) :
    ∃ l : PetersenEdge → ℕ, (∑ e, l e) = m ∧ (∀ e f, l e ≤ l f + 1) ∧
      ∀ p : ℝ, reliability G p =
        ∑ k ∈ Finset.range 7, (deletionCoefficient l k : ℝ) * p^(m-k) * (1-p)^k := by
  obtain ⟨l,v,edge,near,_,onto,kernel,ends⟩ := balanced
  have size : Fintype.card (NewEdge l) = m := by simpa using Fintype.card_congr edge
  exact ⟨l,(card_newEdge l).symm.trans size,near,
    weak_reliability_seven G l v edge onto kernel ends hm⟩

end OMA.S_arxiv_2407_20217.WeakChains

#print axioms OMA.S_arxiv_2407_20217.WeakChains.weak_reliability_seven
#print axioms OMA.S_arxiv_2407_20217.WeakChains.polynomial_of_balanced

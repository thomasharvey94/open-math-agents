import SixSwitch

namespace OMA.S_arxiv_2407_20217

open Classical in
/-- All sets of k failed link labels share the given total probability mass. -/
noncomputable def outageAvailability {n m} (G : MultiGraph n m) (mass : ℕ → ℝ) :=
  ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset,
    if ConnectedWith G (Finset.univ \ T) then mass T.card / (m.choose T.card : ℝ) else 0

namespace ForestContractions.Small

theorem template_outage_law (t : Fin 10) (mass : ℕ → ℝ) :
    outageAvailability (template t) mass = ∑ k ∈ Finset.range 7,
      (PositiveChains.deletionCoefficient (len t) k : ℝ) * (mass k / ((sites t+5).choose k : ℝ)) := by
  classical
  obtain ⟨v,edge,_,_,onto,kernel,ends⟩ := small_fixed t
  let good (T : Finset (NewEdge (len t))) := ConnectedWith (template t) (Finset.univ \ T.map edge.toEmbedding)
  let w (k : ℕ) := mass k / ((sites t+5).choose k : ℝ)
  have reindex : outageAvailability (template t) mass =
      ∑ T ∈ (Finset.univ : Finset (NewEdge (len t))).powerset, if good T then w T.card else 0 := by
    symm
    unfold outageAvailability
    apply Finset.sum_bij (fun T _ => T.map edge.toEmbedding)
    · simp
    · exact fun T _ U _ h => Finset.map_injective _ h
    · intro S _
      refine ⟨S.map edge.symm.toEmbedding,by simp,?_⟩
      ext e
      simp
    · intro T _
      simp [good,w]
  rw [reindex,Finset.sum_powerset]
  have total : Fintype.card (NewEdge (len t)) = sites t+5 := by simpa using Fintype.card_congr edge
  rw [Finset.card_univ,total]
  have at_k (k : ℕ) :
      (∑ T ∈ (Finset.univ : Finset (NewEdge (len t))).powersetCard k, if good T then w T.card else 0) =
        (PositiveChains.deletionCoefficient (len t) k : ℝ) * w k := by
    let F := (Finset.univ : Finset (NewEdge (len t))).powersetCard k
    calc
      _ = ∑ T ∈ F, if good T then w k else 0 := Finset.sum_congr rfl
        (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2])
      _ = ((F.filter good).card : ℝ) * w k := by rw [← Finset.sum_filter]; simp
      _ = _ := by rw [show (F.filter good).card = _ from
          WeakChains.count_weak_failures (template t) (len t) v edge onto kernel ends k]
  simp_rw [at_k]
  symm
  have hm : 6 ≤ sites t+5 := by unfold sites; omega
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ h
  have hk : 6 < k := by simp only [Finset.mem_range] at h; omega
  simp [PositiveChains.deletionCoefficient_eq_zero hk]

/-- Exact operating rule for exchangeable outages. The zero, one, two, three
and seven-or-more failure probabilities cancel between the two physical layouts. -/
theorem six_common_shock (mass : ℕ → ℝ) :
    2310 * (outageAvailability (template 5) mass - outageAvailability (template 6) mass) =
      7 * mass 4 + 10 * mass 5 - 5 * mass 6 := by
  rw [template_outage_law,template_outage_law]
  rw [lengths_match 5,lengths_match 6]
  simp_rw [TemplateProfiles.coefficient]
  have size5 : sites 5+5=11 := rfl
  have size6 : sites 6+5=11 := rfl
  have high : TemplateProfiles.profile 5 = [1,11,55,163,310,370,224] := rfl
  have low : TemplateProfiles.profile 6 = [1,11,55,163,309,368,225] := rfl
  rw [size5,size6,high,low]
  norm_num [Finset.sum_range_succ,Nat.choose,List.getD]
  ring

end ForestContractions.Small
end OMA.S_arxiv_2407_20217

#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.six_common_shock

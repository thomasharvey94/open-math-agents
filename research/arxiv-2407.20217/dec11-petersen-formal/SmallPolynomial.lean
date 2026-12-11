import ContractSmall
import WeakReliability

namespace OMA.S_arxiv_2407_20217.ForestContractions.Small

theorem template_reliability (k : Fin 10) (p : ℝ) :
    reliability (template k) p = ∑ j ∈ Finset.range 7,
      (PositiveChains.deletionCoefficient (len k) j : ℝ)*p^(sites k+5-j)*(1-p)^j := by
  obtain ⟨v,edge,_,_,onto,kernel,ends⟩ := small_fixed k
  have hm : 6 ≤ sites k + 5 := by unfold sites; omega
  exact WeakChains.weak_reliability_seven _ _ v edge onto kernel ends hm p

end OMA.S_arxiv_2407_20217.ForestContractions.Small

#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.template_reliability

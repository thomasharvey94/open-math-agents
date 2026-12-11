import SmallPolynomial
import TemplateProfiles
import Reliability

namespace OMA.S_arxiv_2407_20217.ForestContractions.Small

theorem lengths_match (t : Fin 10) : len t = TemplateProfiles.length t := by
  have all : ∀ k : Fin 10, ∀ e : PetersenEdge, len k e = TemplateProfiles.length k e := by decide +kernel
  exact funext (all t)

/-- Numeric deletion counts of the actual ten physical contraction templates. -/
theorem small_profile_polynomial (t : Fin 10) (p : ℝ) :
    reliability (template t) p = ∑ k ∈ Finset.range 7,
      (((TemplateProfiles.profile t).getD k 0 : ℕ) : ℝ)*p^(sites t+5-k)*(1-p)^k := by
  rw [template_reliability,lengths_match]
  simp_rw [TemplateProfiles.coefficient]

private theorem high_network (p : ℝ) :
    reliability (template 5) p = SixTerminal.reliability SixTerminal.high p := by
  rw [small_profile_polynomial]
  have links : sites 5+5 = 11 := rfl
  have row : TemplateProfiles.profile 5 = [1,11,55,163,310,370,224] := rfl
  rw [links,row]
  norm_num [SixTerminal.reliability,SixTerminal.high,SixTerminal.Profile.vals,
    SixTerminal.basis,Fin.sum_univ_succ,Finset.sum_range_succ,List.getD]
  ring

private theorem low_network (p : ℝ) :
    reliability (template 6) p = SixTerminal.reliability SixTerminal.low p := by
  rw [small_profile_polynomial]
  have links : sites 6+5 = 11 := rfl
  have row : TemplateProfiles.profile 6 = [1,11,55,163,309,368,225] := rfl
  rw [links,row]
  norm_num [SixTerminal.reliability,SixTerminal.low,SixTerminal.Profile.vals,
    SixTerminal.basis,Fin.sum_univ_succ,Finset.sum_range_succ,List.getD]
  ring

/-- Exact switch for the two actual balanced six-site eleven-link networks. -/
theorem six_site_switch {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (reliability (template 5) p < reliability (template 6) p ↔ p < SixTerminal.crossing) ∧
    (reliability (template 5) p = reliability (template 6) p ↔ p = SixTerminal.crossing) ∧
    (reliability (template 6) p < reliability (template 5) p ↔ SixTerminal.crossing < p) := by
  rw [high_network,low_network]
  exact SixTerminal.crossing_classifies hp hp'

end OMA.S_arxiv_2407_20217.ForestContractions.Small

#print axioms OMA.S_arxiv_2407_20217.ForestContractions.Small.six_site_switch

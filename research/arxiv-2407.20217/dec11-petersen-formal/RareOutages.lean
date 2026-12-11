import KernelBalance
import GenericChainRelabel
import PetersenCounts

namespace OMA.S_arxiv_2407_20217.GeneralChains
open Filter
open scoped Topology

/-- Counts for the actual declared Petersen graph certify its tolerance of
every set of at most two failed corridors. -/
theorem petersen_tolerates_two : ToleratesTwo petersenEdge := by
  classical
  intro S hS
  let k := S.card
  let all := (Finset.univ : Finset PetersenEdge).powersetCard k
  have hist := PetersenCounts.connectedDeletions_lookup k
  have expr : (all.filter (KernelSurvives petersenEdge)).card = PetersenCounts.connectedDeletions k := by
    unfold PetersenCounts.connectedDeletions
    apply congrArg Finset.card
    ext T
    constructor
    · intro ht
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hs,h⟩
    · intro ht
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hs,h⟩
  have count := expr.trans hist
  have total : all.card = ([1,15,105,445,1230,2172,2000] : List ℕ).getD k 0 := by
    have size : (Finset.univ : Finset PetersenEdge).card = 15 := by decide
    have hk : k ≤ 2 := hS
    change ((Finset.univ : Finset PetersenEdge).powersetCard k).card = _
    rw [Finset.card_powersetCard,size]
    interval_cases k <;> decide
  have same : all.filter (KernelSurvives petersenEdge) = all :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (count.trans total.symm).ge
  exact Finset.filter_eq_self.mp same S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩)

private def score (m : ℕ) (a : ℕ → ℕ) (p : ℝ) :=
  ∑ k ∈ Finset.range 7, (a k : ℝ)*p^(m-k)*(1-p)^k

private theorem two_leads {m : ℕ} (hm : 6 ≤ m) (a b : ℕ → ℕ)
    (eq0 : a 0 = b 0) (eq1 : a 1 = b 1) (lt2 : a 2 < b 2) :
    ∀ᶠ p in 𝓝 (1 : ℝ), 0 < p → p < 1 → score m a p < score m b p := by
  let gap (p : ℝ) := ∑ i ∈ Finset.range 5,
    ((b (i+2) : ℝ) - a (i+2))*p^(4-i)*(1-p)^i
  have positive : 0 < gap 1 := by
    have hcast : (a 2 : ℝ) < b 2 := by exact_mod_cast lt2
    simpa [gap,Finset.sum_range_succ] using sub_pos.mpr hcast
  have cont : Continuous gap := by unfold gap; fun_prop
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds positive)] with p good
  intro hp hp'
  have factor (f : ℕ → ℕ) : score m f p = p^(m-6) *
      ∑ k ∈ Finset.range 7, (f k : ℝ)*p^(6-k)*(1-p)^k := by
    unfold score
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have bound := Finset.mem_range.mp hk
    have power : m-k = (m-6)+(6-k) := by omega
    rw [power,pow_add]
    ring
  have identity : score m b p - score m a p = p^(m-6)*(1-p)^2*gap p := by
    rw [factor a,factor b]
    simp [gap,Finset.sum_range_succ,eq0,eq1]
    ring
  apply sub_pos.mp
  rw [identity]
  exact mul_pos (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)) good

/-- In the rare-failure regime any balanced eligible layout strictly improves
any unbalanced eligible layout of the same size, even on different backbones. -/
theorem near_one_prefers_balanced {n m} {G H : MultiGraph n m} {K J : Kernel}
    {x y : PetersenEdge → ℕ} (g : Representation K x G) (h : Representation J y H)
    (hK : ToleratesTwo K) (hJ : ToleratesTwo J) (hm : 6 ≤ m)
    (unbalanced : ¬∀ i j, x i ≤ x j+1) (balanced : ∀ i j, y i ≤ y j+1) :
    ∀ᶠ p in 𝓝 (1 : ℝ), 0 < p → p < 1 → reliability G p < reliability H p := by
  obtain ⟨sx,fx,_⟩ := representation_consequences g
  obtain ⟨sy,fy,_⟩ := representation_consequences h
  have same := sx.trans sy.symm
  have gx := first_coefficients hK x
  have gy := first_coefficients hJ y
  have strict := (two_deletion_dominance hK hJ x y same balanced).2 unbalanced
  filter_upwards [two_leads hm _ _ (gx.1.trans gy.1.symm) (gx.2.trans (same.trans gy.2.symm)) strict] with p good
  intro hp hp'
  rw [fx,fy]
  exact good hp hp'

end OMA.S_arxiv_2407_20217.GeneralChains

#print axioms OMA.S_arxiv_2407_20217.GeneralChains.near_one_prefers_balanced

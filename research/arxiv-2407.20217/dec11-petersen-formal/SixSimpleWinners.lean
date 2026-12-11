import SixSimpleCounts
import ContractSmall

namespace OMA.S_arxiv_2407_20217.SixSimple
open ForestContractions.Small MultiGraphRelabel

def frequency (G : MultiGraph 6 11) (a b : Fin 6) :=
  (Finset.univ.filter (fun e => G e=(a,b) ∨ G e=(b,a))).card

theorem frequency_correct (G : MultiGraph 6 11) (a b : Fin 6) :
    endpointCount G a b = frequency G a b := by
  classical
  unfold endpointCount frequency
  congr 1
  ext e
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [Endpoints]

private def highMap : Fin 6 → Fin 6 := ![2,5,1,4,0,3]
private def lowMap : Fin 6 → Fin 6 := ![2,5,0,1,3,4]

theorem high_relabel : Nonempty (MultiGraphRelabel (rep 8) (template 5)) := by
  let v := Equiv.ofBijective highMap (Finite.injective_iff_bijective.mp (by unfold Function.Injective; decide))
  obtain ⟨r⟩ := of_endpointCounts (rep 8) (template 5) v (by
    intro a b
    rw [frequency_correct,template_endpointCount]
    change frequency (rep 8) a b = templateMultiplicity 5 (highMap a) (highMap b)
    fin_cases a <;> fin_cases b <;> decide)
  exact ⟨r⟩

theorem low_relabel : Nonempty (MultiGraphRelabel (rep 6) (template 6)) := by
  let v := Equiv.ofBijective lowMap (Finite.injective_iff_bijective.mp (by unfold Function.Injective; decide))
  obtain ⟨r⟩ := of_endpointCounts (rep 6) (template 6) v (by
    intro a b
    rw [frequency_correct,template_endpointCount]
    change frequency (rep 6) a b = templateMultiplicity 6 (lowMap a) (lowMap b)
    fin_cases a <;> fin_cases b <;> decide)
  exact ⟨r⟩

theorem high_balanced : BalancedWeakSubdivision (rep 8) := by
  obtain ⟨r⟩ := high_relabel
  exact r.balancedWeakSubdivision_iff.mpr (small_witness 5)

theorem low_balanced : BalancedWeakSubdivision (rep 6) := by
  obtain ⟨r⟩ := low_relabel
  exact r.balancedWeakSubdivision_iff.mpr (small_witness 6)

theorem rep_connected (s : Shape) : ConnectedWith (rep s) Finset.univ := by
  have one := profile_checked s 11 le_rfl
  have val : (profile s).getD 11 0 = 1 := by fin_cases s <;> rfl
  rw [val] at one
  by_contra h
  classical
  unfold ThreeSites.count at one
  have empty : ((Finset.univ : Finset (Fin 11)).powersetCard 11).filter (ConnectedWith (rep s)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨size,c⟩ := Finset.mem_filter.mp hs
    have eq : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa using (Finset.mem_powersetCard.mp size).2.ge)
    exact h (eq ▸ c)
  rw [empty] at one
  contradiction

theorem nonwinner (s : Shape) (h : s ≠ 6) (h' : s ≠ 8) :
    (∀ k ≤ 11, ThreeSites.count (rep s) k ≤ ThreeSites.count (rep 8) k) ∧
      ThreeSites.count (rep s) 5 < ThreeSites.count (rep 8) 5 := by
  have table : ∀ a : Shape, a ≠ 6 → a ≠ 8 →
      (∀ k : Fin 12, (profile a).getD k.val 0 ≤ (profile 8).getD k.val 0) ∧
      (profile a).getD 5 0 < (profile 8).getD 5 0 := by decide +kernel
  obtain ⟨weak,strict⟩ := table s h h'
  constructor
  · intro k hk
    rw [profile_checked s k hk,profile_checked 8 k hk]
    exact weak ⟨k,by omega⟩
  · rw [profile_checked s 5 (by decide),profile_checked 8 5 (by decide)]
    exact strict

end OMA.S_arxiv_2407_20217.SixSimple
#print axioms OMA.S_arxiv_2407_20217.SixSimple.high_balanced
#print axioms OMA.S_arxiv_2407_20217.SixSimple.low_balanced
#print axioms OMA.S_arxiv_2407_20217.SixSimple.nonwinner

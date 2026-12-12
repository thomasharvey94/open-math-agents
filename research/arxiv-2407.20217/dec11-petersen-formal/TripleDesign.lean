import TripleWitness
import TripleThreshold

namespace OMA.S_arxiv_2407_20217.Triples
open Finset PairDesign Filter
open scoped Topology
variable {n m : ℕ}

def Best (G : MultiGraph n m) : Prop :=
  Ideal G ∧ 6*((successful G 3).card : ℤ) = optimumSix m

/-- First maximize safe pairs, then safe triples. One Petersen layout
attains both objectives. Every other count vector losing at either of
these stages loses throughout a single interval near p = 1. -/
theorem joint_design (n : ℕ) (large : 10 ≤ n) :
    ∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧ BalancedWeakSubdivision H ∧ Best H ∧
      (∀ G : MultiGraph n (n+5), ConnectedWith G univ →
        (successful G 2).card ≤ (successful H 2).card ∧
        ((successful G 2).card = (successful H 2).card →
          (successful G 3).card ≤ (successful H 3).card)) ∧
      (∀ p : ℝ, 0 < p → p < 1 → tailCost H p < p^4 → cost3 H p < p^3 →
        ∀ G : MultiGraph n (n+5), ConnectedWith G univ → ¬Best G →
          reliability G p < reliability H p) ∧
      (∀ᶠ p in 𝓝 (1 : ℝ), 0 < p → p < 1 →
        ∀ G : MultiGraph n (n+5), ConnectedWith G univ → ¬Best G →
          reliability G p < reliability H p) := by
  obtain ⟨H,h,bal,ideal,score⟩ := witness n large
  have m : 15 ≤ n+5 := by omega
  have opt := (universal_bound h rfl m).2.mpr ideal
  have compare (p : ℝ) (hp : 0 < p) (hp' : p < 1) (first : tailCost H p < p^4)
      (second : cost3 H p < p^3) (G : MultiGraph n (n+5)) (ok : ConnectedWith G univ)
      (lose : ¬Best G) : reliability G p < reliability H p := by
    obtain ⟨r,_⟩ := ideal
    obtain ⟨le,eq⟩ := universal_bound ok rfl m
    by_cases key : Ideal G
    · have tie := eq.mpr key
      have cap := triple_bound key rfl m
      have less : 6*((successful G 3).card : ℤ) ≠ optimumSix (n+5) :=
        fun good => lose ⟨key,good⟩
      exact threshold3 rfl m r (by omega) (by omega) hp hp' second
    · have below := mt eq.mp key
      exact threshold rfl m r (by omega) hp hp' first
  refine ⟨H,h,bal,⟨ideal,score⟩,?_,compare,?_⟩
  · intro G ok
    obtain ⟨le,eq⟩ := universal_bound ok rfl m
    refine ⟨by omega,fun same => ?_⟩
    have c := triple_bound (eq.mp (by omega)) rfl m
    omega
  · filter_upwards [threshold_eventually H,threshold3_eventually H] with p a b
    exact fun hp hp' => compare p hp hp' a b

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.joint_design

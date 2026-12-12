import TripleCost
import RegularCore

namespace OMA.S_arxiv_2407_20217.Triples
open Finset Balance CutShift PairDesign
variable {n m : ℕ} {G : MultiGraph n m}

def optimumSix (m : ℕ) :=
  let q : ℤ := (m/15 : ℕ)
  let r : ℤ := (m%15 : ℕ)
  grossSix q r - 6*loss q r

/-- An upper bound for three-link outage resilience among all networks
attaining the optimum for two outages. -/
theorem triple_bound (ideal : Ideal G) (surplus : m = n+5) (large : 15 ≤ m) :
    6*((successful G 3).card : ℤ) ≤ optimumSix m := by
  classical
  obtain ⟨h,full,bal⟩ := ideal
  obtain ⟨tag,core⟩ := full_of_fifteen h surplus full
  let V := univ.image tag
  let x (i) : ℤ := width h i
  let q : ℤ := (m/15 : ℕ)
  let r : ℤ := (m%15 : ℕ)
  have sx : ∑ i, x i = 15*q+r := by
    unfold x
    rw [← Nat.cast_sum,width_sum]
    unfold q r
    omega
  have size : (univ : Finset ↥(roots G)).card = 15 := by rw [card_univ,Fintype.card_coe,full]
  have gross := balanced_total _ x q r size bal sx
  have twice (i) : (∑ v ∈ V, if i ∈ star G tag v then (1:ℤ) else 0) = 2 := by
    rw [sum_boole,show V = univ.image tag from rfl,core.twice]
    norm_num
  have penalty := (star_bound V (star G tag) x q r (by unfold q; omega) bal sx
    core.verts (fun _ hv => (core.degree hv).1) twice).1
  let U := (univ : Finset ↥(roots G)).powersetCard 3
  let P := U.filter (allowed G tag)
  let F := V.image (star G tag)
  let weight (A : Finset ↥(roots G)) := ∏ i ∈ A, x i
  have sep : Disjoint P F := by
    apply disjoint_left.mpr
    intro A hp hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact core.star_fails hv (mem_filter.mp hp).2
  have sub : P ∪ F ⊆ U := by
    apply union_subset (filter_subset _ _)
    intro A hA
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
    exact mem_powersetCard.mpr ⟨subset_univ _,(core.degree hv).1⟩
  have combined : ∑ A ∈ P ∪ F, weight A ≤ total univ x :=
    sum_le_sum_of_subset_of_nonneg sub (fun A _ _ =>
      prod_nonneg (fun i _ => Int.natCast_nonneg _))
  have test (D : Finset (Fin m)) : ConnectedWith G Dᶜ ↔
      Set.InjOn (leader h) ↑D ∧ CoreConnected G tag (D.image (leader h)) := by
    rw [project_failures h D,core_iff core.rel (retained_labels h D)]
  have valid : ((successful G 3).card : ℤ) = ∑ A ∈ P, weight A := by
    rw [label_count G (physical h),core_count h tag test]
    simp only [coreCoeff,Nat.cast_sum,Nat.cast_prod,P,U,weight,x]
  have stars : ∑ A ∈ F, weight A = ∑ v ∈ V, ∏ i ∈ star G tag v, x i :=
    sum_image core.different
  rw [sum_union sep,stars,← valid] at combined
  change _ ≤ grossSix q r - 6*loss q r
  linarith only [penalty,combined,gross]

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.triple_bound

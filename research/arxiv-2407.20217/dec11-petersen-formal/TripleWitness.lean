import PetersenStars
import TripleUpper
import SharpPairs

namespace OMA.S_arxiv_2407_20217.Triples
open Finset Balance PositiveChains PairDesign

private theorem pStar_fails (v : PetersenVertex) : ¬KernelSurvives (pStar v) := by
  intro ok
  let u : PetersenVertex := (!v.1,v.2)
  have ne : u ≠ v := by
    intro h
    have same : (!v.1) = v.1 := congrArg Prod.fst h
    cases hv : v.1 <;> simp [hv] at same
  have blocked (w : PetersenVertex) (path : Relation.ReflTransGen
      (fun a b => ∃ i ∉ pStar v, Endpoints (petersenEdge i) a b) u w) : w ≠ v := by
    induction path with
    | refl => exact ne
    | tail _ h _ =>
      obtain ⟨i,out,dir|rev⟩ := h <;> intro eq <;> apply out
      · simp [pStar,dir,eq]
      · simp [pStar,rev,eq]
  exact blocked v (ok u v) rfl

open Classical in
theorem subtract_stars (x : PetersenEdge → ℕ) :
    (deletionCoefficient x 3 : ℤ) + (∑ v, ∏ i ∈ pStar v, (x i : ℤ)) =
      total univ (fun i => (x i : ℤ)) := by
  classical
  let U := (univ : Finset PetersenEdge).powersetCard 3
  let P := U.filter KernelSurvives
  let F := univ.image pStar
  have sep : Disjoint P F := by
    apply disjoint_left.mpr
    intro A ha hA
    obtain ⟨v,_,rfl⟩ := mem_image.mp hA
    exact pStar_fails v (mem_filter.mp ha).2
  have sub : P ∪ F ⊆ U := by
    apply union_subset (filter_subset _ _)
    intro A hA
    obtain ⟨v,_,rfl⟩ := mem_image.mp hA
    exact mem_powersetCard.mpr ⟨subset_univ _,pFacts.1 _⟩
  have inj : Function.Injective pStar := fun _ _ => pFacts.2.1 _ _
  have ten : F.card = 10 := by
    unfold F
    rw [card_image_of_injective _ inj]
    decide
  have count : P.card = 445 := by
    have eq : P.card = PetersenCounts.connectedDeletions 3 := by
      unfold PetersenCounts.connectedDeletions
      apply congrArg Finset.card
      ext T
      exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
    rw [eq,PetersenCounts.connectedDeletions_lookup]
    decide
  have cover : P ∪ F = U := by
    apply eq_of_subset_of_card_le sub
    rw [card_union_of_disjoint sep,count,ten]
    unfold U
    rw [card_powersetCard, show (univ : Finset PetersenEdge).card = 15 by decide]
    decide
  change _ + _ = ∑ A ∈ U, ∏ i ∈ A, (x i : ℤ)
  rw [← cover,sum_union sep]
  unfold F
  rw [sum_image inj.injOn]
  simp only [deletionCoefficient,Nat.cast_sum,Nat.cast_prod,P,U]

theorem witness (n : ℕ) (large : 10 ≤ n) :
    ∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧ BalancedWeakSubdivision H ∧
      Ideal H ∧ 6*((successful H 3).card : ℤ) = optimumSix (n+5) := by
  classical
  let q := (n+5)/15
  let r : Fin 15 := ⟨(n+5)%15,by omega⟩
  let L := chooseLong r
  let x := plannerLength q L
  let y (i) : ℤ := x i
  have hq : 0 < q := by unfold q; omega
  have pos (i) : 0 < x i := by unfold x plannerLength; omega
  have size : (univ : Finset PetersenEdge).card = 15 := by decide
  have sx : ∑ i, x i = n+5 := by
    have eq := (chooseFacts r).1
    rw [show x = plannerLength q (chooseLong r) from rfl,planner_sum,eq]
    unfold q r
    dsimp
    omega
  have sy : ∑ i, y i = 15*(q : ℤ)+r.val := by
    unfold y
    rw [← Nat.cast_sum,sx]
    unfold q r
    dsimp
    omega
  have bal : BalancedAt univ q y := by
    intro i _
    by_cases hit : i ∈ L <;> simp [y,x,plannerLength,hit]
  have even (i j) : x i ≤ x j+1 := by
    unfold x plannerLength
    split_ifs <;> omega
  let v : RawVertex x ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [card_rawVertex x pos,sx,Nat.add_sub_cancel])
  let e : NewEdge x ≃ Fin (n+5) := Fintype.equivFinOfCardEq ((card_newEdge x).trans sx)
  let H := graphOfLabels x v e
  have conn : ConnectedWith H univ := connected_graphOfLabels x pos v e
  have ix (k) : (successful H k).card = deletionCoefficient x k := by
    rw [label_count H e]
    exact count_connected_failures pos v e k
  have best : ((successful H 2).card : ℤ) = target (n+5) := by
    have same : deletionCoefficient x 2 = GeneralChains.deletionCoefficient petersenEdge x 2 := by
      unfold deletionCoefficient GeneralChains.deletionCoefficient
      congr 1
    rw [ix,same,GeneralChains.two_coefficient GeneralChains.petersen_tolerates_two]
    exact pairCount_fifteen_exact _ y q r.val size bal sy
  refine ⟨H,conn,balanced_graphOfLabels x pos even v e,
    (universal_bound conn rfl (by omega)).2.mp best,?_⟩
  have twice (i : PetersenEdge) : (∑ v, if i ∈ pStar v then (1:ℤ) else 0) = 2 := by
    rw [sum_boole,pFacts.2.2]
    norm_num
  have penalty := (star_bound univ pStar y q r.val (by exact_mod_cast hq) bal sy (by decide)
    (fun v _ => pFacts.1 v) twice).2 (fun v _ => spread q r v)
  have gross := balanced_total _ y q r.val size bal sy
  have eq : (deletionCoefficient x 3 : ℤ) + (∑ v, ∏ i ∈ pStar v, y i) = total univ y :=
    subtract_stars x
  rw [ix]
  change _ = grossSix q r.val - 6*loss q r.val
  linarith only [penalty,gross,eq]

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.witness

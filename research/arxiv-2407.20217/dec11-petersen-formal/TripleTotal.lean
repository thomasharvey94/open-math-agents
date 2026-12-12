import Balance

namespace OMA.S_arxiv_2407_20217.Triples
open Finset Balance
variable {E : Type}

def total (s : Finset E) (x : E → ℤ) :=
  ∑ A ∈ s.powersetCard 3, ∏ i ∈ A, x i

private theorem insert_step [DecidableEq E] (s : Finset E) (x : E → ℤ) (i : E) (hi : i ∉ s) :
    total (insert i s) x = total s x + x i * pairCount s x := by
  unfold total pairCount
  rw [powersetCard_succ_insert hi 2]
  have disj : Disjoint (s.powersetCard 3) ((s.powersetCard 2).image (insert i)) := by
    apply disjoint_left.mpr
    intro A hA hB
    obtain ⟨B,_,rfl⟩ := mem_image.mp hB
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  have absent {A} (h : A ∈ s.powersetCard 2) : i ∉ A :=
    fun hin => hi ((mem_powersetCard.mp h).1 hin)
  rw [sum_union disj,sum_image]
  · rw [mul_sum]
    congr 1
    exact sum_congr rfl fun _ h => prod_insert (absent h)
  · intro A hA B hB h
    simpa [absent hA,absent hB] using congrArg (fun S : Finset E => S.erase i) h

theorem newton_three (s : Finset E) (x : E → ℤ) :
    6 * total s x + 3*(∑ i ∈ s, x i)*(∑ i ∈ s, (x i)^2) =
      (∑ i ∈ s, x i)^3 + 2*(∑ i ∈ s, (x i)^3) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have empty : (∅ : Finset E).powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [total,empty]
  | @insert i s hi ih =>
    rw [insert_step _ _ _ hi,sum_insert hi,sum_insert hi,sum_insert hi]
    linarith only [ih,congrArg (fun z => (x i)*z) (double_pairCount s x)]

/-- The weighted number of triples before subtracting the cuts.
r is the number of long corridors and q is the shorter length. -/
def grossSix (q r : ℤ) :=
  2730*q^3+546*r*q^2+39*r*(r-1)*q+r*(r-1)*(r-2)

theorem balanced_total (s : Finset E) (x : E → ℤ) (q r : ℤ) (size : s.card = 15)
    (bal : BalancedAt s q x) (sx : (∑ i ∈ s, x i) = 15*q+r) :
    6 * total s x = grossSix q r := by
  have sq := balanced_squares s x q r bal (by rw [size]; simpa using sx)
  rw [size] at sq
  have cube : (∑ i ∈ s, (x i)^3) = (3*q^2+3*q+1)*(15*q+r) - 15*(2*q^3+3*q^2+q) := by
    have const : 15*(2*q^3+3*q^2+q) = ∑ _i ∈ s, (2*q^3+3*q^2+q) := by simp [size]
    rw [const,← sx,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rcases bal i hi with h|h <;> rw [h] <;> ring
  have id := newton_three s x
  rw [sx,sq,cube] at id
  norm_num at id
  unfold grossSix
  linarith only [id]

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.balanced_total

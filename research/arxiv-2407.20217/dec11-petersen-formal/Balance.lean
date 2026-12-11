import Mathlib

namespace OMA.S_arxiv_2407_20217.Balance

open Finset

variable {ι : Type*}

/-- The two adjacent values in a balanced integer allocation with lower value q. -/
def BalancedAt (s : Finset ι) (q : ℤ) (x : ι → ℤ) : Prop :=
  ∀ i ∈ s, x i = q ∨ x i = q + 1

private def excess (q z : ℤ) := (z-q)*(z-q-1)

private theorem excess_nonneg (q z : ℤ) : 0 ≤ excess q z := by
  unfold excess
  by_cases h : z ≤ q
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem excess_gap (q z : ℤ) (h : ¬(z=q ∨ z=q+1)) : 2 ≤ excess q z := by
  unfold excess
  by_cases lo : z < q
  · have hp : 0 ≤ (q-z-1)*(q-z+2) := mul_nonneg (by omega) (by omega)
    nlinarith
  · have hp : 0 ≤ (z-q-2)*(z-q+1) := mul_nonneg (by omega) (by omega)
    nlinarith

private theorem squares_identity (s : Finset ι) (x : ι → ℤ) (q : ℤ) :
    (∑ i ∈ s, (x i)^2) =
      (2*q+1)*(∑ i ∈ s, x i) - s.card*q*(q+1) + ∑ i ∈ s, excess q (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [ih]
    unfold excess
    ring

/-- The exact balanced objective for a total n*q+r. -/
theorem balanced_squares (s : Finset ι) (y : ι → ℤ) (q r : ℤ)
    (hy : BalancedAt s q y) (hs : ∑ i ∈ s, y i = s.card*q+r) :
    ∑ i ∈ s, (y i)^2 = s.card*q^2+(2*q+1)*r := by
  have hz : ∑ i ∈ s, excess q (y i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases hy i hi with h|h <;> simp [h,excess]
  rw [squares_identity s y q,hs,hz]
  ring

/-- Every unbalanced allocation of the same total adds at least two square units. -/
theorem squares_gap (s : Finset ι) (x y : ι → ℤ) (q : ℤ) (hy : BalancedAt s q y)
    (same : ∑ i ∈ s, x i = ∑ i ∈ s, y i) :
    (∑ i ∈ s, (y i)^2) ≤ ∑ i ∈ s, (x i)^2 ∧
    (¬BalancedAt s q x → (∑ i ∈ s, (y i)^2)+2 ≤ ∑ i ∈ s, (x i)^2) := by
  have hbal := balanced_squares s y q ((∑ i ∈ s, y i)-s.card*q) hy (by ring)
  rw [squares_identity s x q,same,hbal]
  have hn := sum_nonneg (s:=s) (f:=fun i => excess q (x i)) (fun i _ => excess_nonneg q (x i))
  constructor
  · linarith only [hn]
  · intro no
    simp only [BalancedAt,not_forall] at no
    obtain ⟨i,hi,hnz⟩ := no
    have hsingle := single_le_sum (f:=fun i => excess q (x i))
      (fun j (_ : j∈s) => excess_nonneg q (x j)) hi
    linarith only [hsingle,excess_gap q (x i) hnz]

/-- Degree two elementary symmetric polynomial, indexed by actual two-element supports. -/
def pairCount (s : Finset ι) (x : ι → ℤ) : ℤ :=
  ∑ S ∈ s.powersetCard 2, ∏ i ∈ S, x i

private theorem pairCount_insert [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i∉s)
    (x : ι → ℤ) : pairCount (insert i s) x = pairCount s x + x i * ∑ j∈s,x j := by
  unfold pairCount
  rw [powersetCard_succ_insert hi 1]
  have disj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert i)) := by
    apply disjoint_left.mpr
    intro A hA hB
    obtain ⟨B,_,rfl⟩ := mem_image.mp hB
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  rw [sum_union disj,sum_image]
  · congr 1
    rw [powersetCard_one, sum_map, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hij]
  · intro A hA B hB h
    have ha : i∉A := fun hin => hi ((mem_powersetCard.mp hA).1 hin)
    have hb : i∉B := fun hin => hi ((mem_powersetCard.mp hB).1 hin)
    simpa [ha,hb] using congrArg (fun S : Finset ι => S.erase i) h

theorem double_pairCount (s : Finset ι) (x : ι → ℤ) :
    2*pairCount s x + (∑ i∈s,(x i)^2) = (∑ i∈s,x i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [pairCount,he]
  | @insert i s hi ih =>
    rw [pairCount_insert s i hi, sum_insert hi, sum_insert hi]
    linarith only [ih]

/-- Every unbalanced vector loses at least one two-deletion outcome. -/
theorem pairCount_gap (s : Finset ι) (x y : ι → ℤ) (q : ℤ) (hy : BalancedAt s q y)
    (same : ∑ i ∈ s, x i = ∑ i ∈ s, y i) :
    pairCount s x ≤ pairCount s y ∧ (¬BalancedAt s q x → pairCount s x + 1 ≤ pairCount s y) := by
  have hx := double_pairCount s x
  rw [same] at hx
  have hy' := double_pairCount s y
  obtain ⟨hw,hs⟩ := squares_gap s x y q hy same
  exact ⟨by linarith, fun h => by linarith [hs h]⟩

theorem pairCount_fifteen_exact (s : Finset ι) (x : ι → ℤ) (q r : ℤ)
    (hcard : s.card = 15) (hx : BalancedAt s q x) (ht : ∑ i∈s,x i = 15*q+r) :
    pairCount s x = 105*q^2 + 14*q*r + r*(r-1)/2 := by
  have hs := balanced_squares s x q r hx (by simpa [hcard] using ht)
  rw [hcard] at hs
  have hp := double_pairCount s x
  rw [ht,hs] at hp
  norm_num at hp
  have he : 2*(pairCount s x - 105*q^2-14*q*r) = r*(r-1) := by linarith only [hp]
  rw [← he]
  omega

/-- A balanced allocation always exists for any prescribed number of upper entries. -/
theorem exists_balanced (s : Finset ι) (q : ℕ) {r : ℕ} (hr : r ≤ s.card) :
    ∃ y : ι → ℕ, BalancedAt s q (fun i => y i) ∧ ∑ i ∈ s, y i = s.card*q+r := by
  classical
  obtain ⟨a,ha,hr⟩ := exists_subset_card_eq hr
  let y (i : ι) : ℕ := q + if i∈a then 1 else 0
  refine ⟨y,?_,?_⟩
  · intro i _
    by_cases hi : i∈a <;> simp [y,hi]
  · simp [y,sum_add_distrib,inter_eq_right.mpr ha,hr]

/-- Pairwise differences of at most one characterize the usual balanced designs. -/
def EvenLengths (s : Finset ι) (x : ι → ℤ) : Prop := ∀ i ∈ s, ∀ j ∈ s, x i ≤ x j + 1

theorem evenLengths_iff (s : Finset ι) (x : ι → ℤ) :
    EvenLengths s x ↔ ∃ q, BalancedAt s q x := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,fun _ hi => False.elim (notMem_empty _ hi)⟩
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image x hs
    refine ⟨x j,fun i hi => ?_⟩
    have hlo := hmin i hi
    have hhi := h i hi j hj
    omega
  · rintro ⟨q,h⟩ i hi j hj
    rcases h i hi with h1|h1 <;> rcases h j hj with h2|h2 <;> omega

/-- Comparison to any balanced vector, with no choice of quotient in the hypotheses. -/
theorem compare_to_any_balanced (s : Finset ι) (x y : ι → ℤ) (hy : EvenLengths s y)
    (same : ∑ i∈s,x i = ∑ i∈s,y i) :
    ((∑ i∈s,(y i)^2) ≤ ∑ i∈s,(x i)^2) ∧ pairCount s x ≤ pairCount s y ∧
    (¬EvenLengths s x → ((∑ i∈s,(y i)^2)+2 ≤ ∑ i∈s,(x i)^2) ∧
      pairCount s x+1 ≤ pairCount s y) := by
  obtain ⟨q,h⟩ := (evenLengths_iff s y).mp hy
  have hs := squares_gap s x y q h same
  have hp := pairCount_gap s x y q h same
  refine ⟨hs.1,hp.1,fun hx => ?_⟩
  have hbad : ¬ BalancedAt s q x := fun hgood => hx ((evenLengths_iff s x).mpr ⟨q,hgood⟩)
  exact ⟨hs.2 hbad,hp.2 hbad⟩

/-- For every nonnegative total length, the optimum on fifteen chains is attained.
An allocation with any two chain lengths differing by at least two loses a deletion pair. -/
theorem fifteen_design (s : Finset ι) (hcard : s.card = 15) (m : ℕ) :
    let q : ℤ := (m / 15 : ℕ)
    let r : ℤ := (m % 15 : ℕ)
    ∃ y : ι → ℕ, (∑ i∈s,y i) = m ∧ BalancedAt s q (fun i => y i) ∧
      pairCount s (fun i => y i) = 105*q^2 + 14*q*r + r*(r-1)/2 ∧
      ∀ x : ι → ℕ, (∑ i∈s,x i) = m →
        pairCount s (fun i => x i) ≤ pairCount s (fun i => y i) ∧
        (¬EvenLengths s (fun i => x i) →
          (∑ i∈s,(y i : ℤ)^2)+2 ≤ (∑ i∈s,(x i : ℤ)^2) ∧
          pairCount s (fun i => x i)+1 ≤ pairCount s (fun i => y i)) := by
  dsimp only
  have hr : m%15 ≤ s.card := by rw [hcard]; omega
  obtain ⟨y,hy,ht⟩ := exists_balanced s (m/15) hr
  rw [hcard] at ht
  have hm : 15*(m/15)+m%15=m := by omega
  have hy' : ∑ i∈s,y i=m := ht.trans hm
  refine ⟨y,hy',hy,pairCount_fifteen_exact s _ _ _ hcard hy ?_,?_⟩
  · exact_mod_cast ht
  · intro x hx
    have same : (∑ i∈s,(x i : ℤ)) = ∑ i∈s,(y i : ℤ) := by exact_mod_cast hx.trans hy'.symm
    have comp := compare_to_any_balanced s (fun i => x i) (fun i => y i)
      ((evenLengths_iff s _).mpr ⟨_,hy⟩) same
    exact comp.2

end OMA.S_arxiv_2407_20217.Balance

#print axioms OMA.S_arxiv_2407_20217.Balance.compare_to_any_balanced
#print axioms OMA.S_arxiv_2407_20217.Balance.fifteen_design

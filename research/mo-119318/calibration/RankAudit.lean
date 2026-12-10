import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Exact without-replacement calibration of a detector selecting an initial segment
of a split-independent ordering. A bin boundary may omit some singleton prefixes. -/
namespace RankAudit

open Finset
open scoped BigOperators

/-- If the accepted prefix spends at most r calibration examples and contains k held-out
examples, then the fixed prefix of length r+k contains at most r calibration examples.
Only nesting with this single fixed prefix is needed. -/
theorem prefix_crossing {α : Type*} [DecidableEq α] (cal accepted first : Finset α)
    (r k : ℕ) (hlen : first.card = r+k) (hnest : accepted ⊆ first ∨ first ⊆ accepted)
    (hcal : (accepted ∩ cal).card ≤ r) (hheld : k ≤ (accepted \ cal).card) :
    (first ∩ cal).card ≤ r := by
  rcases hnest with hs|hs
  · have hsub : accepted \ cal ⊆ first \ cal := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hs hx,hn⟩
    have h := card_le_card hsub
    have := card_sdiff_add_card_inter first cal
    omega
  · exact (card_le_card (inter_subset_inter_right hs)).trans hcal

/-- For any family of allowed prefixes containing this particular length, the worst
crossing event is exact. Omitting that length (for instance, a tied bin) gives the bound. -/
theorem crossing_iff {α : Type*} [DecidableEq α] (cal first : Finset α)
    (allowed : Finset α → Prop) (r k : ℕ) (hlen : first.card = r+k)
    (hfirst : allowed first) (hnest : ∀ s, allowed s → s ⊆ first ∨ first ⊆ s) :
    (∃ s, allowed s ∧ (s ∩ cal).card ≤ r ∧ k ≤ (s \ cal).card) ↔ (first ∩ cal).card ≤ r := by
  constructor
  · rintro ⟨s,hs,hcal,hheld⟩
    exact prefix_crossing cal s first r k hlen (hnest s hs) hcal hheld
  · intro h
    have := card_sdiff_add_card_inter first cal
    exact ⟨first,hfirst,h,by omega⟩

abbrev Ranks (m n : ℕ) := Fin m ⊕ Fin n
def samples (m n l : ℕ) := (univ : Finset (Ranks m n)).powersetCard l

theorem samples_card (m n l : ℕ) : (samples m n l).card = (m+n).choose l := by
  simp [samples]

/-- Mark exactly j of the first m ranks and l-j of the remaining n ranks. -/
theorem count_fixed (m n l j : ℕ) (hj : j ≤ l) :
    ((samples m n l).filter fun s => s.toLeft.card = j).card =
      m.choose j * n.choose (l-j) := by
  let a := (univ : Finset (Fin m)).powersetCard j
  let b := (univ : Finset (Fin n)).powersetCard (l-j)
  calc
    _ = (a ×ˢ b).card := by
      apply card_bij (fun s _ => (s.toLeft,s.toRight))
      · intro s hs
        obtain ⟨hs,hj'⟩ := mem_filter.mp hs
        have hcard := (mem_powersetCard.mp hs).2
        have hparts := card_toLeft_add_card_toRight (u := s)
        simp [a,b,hj',show s.toRight.card=l-j by omega]
      · intro s _ t _ h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        change s.toLeft=t.toLeft at h₁
        change s.toRight=t.toRight at h₂
        rw [← toLeft_disjSum_toRight (u := s), h₁,h₂,toLeft_disjSum_toRight]
      · rintro ⟨u,v⟩ huv
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        have hu' := (mem_powersetCard.mp hu).2
        have hv' := (mem_powersetCard.mp hv).2
        refine ⟨u.disjSum v,?_,by simp⟩
        simp [samples,card_disjSum,hu',hv',Nat.add_sub_of_le hj]
    _ = _ := by simp [a,b,card_product]

def favorable (m n l r : ℕ) := (samples m n l).filter fun s => s.toLeft.card ≤ r
def tailCount (m n l r : ℕ) := ∑ j ∈ range (r+1), m.choose j * n.choose (l-j)

theorem favorable_card (m n l r : ℕ) (hr : r ≤ l) :
    (favorable m n l r).card = tailCount m n l r := by
  have h := sum_card_fiberwise_eq_card_filter (samples m n l) (range (r+1))
    (fun s => s.toLeft.card)
  simp only [mem_range,Nat.lt_succ_iff] at h
  rw [favorable,← h,tailCount]
  apply sum_congr rfl
  intro j hj
  exact count_fixed m n l j (by have := mem_range.mp hj; omega)

private theorem swap_disjoint (N a b : ℕ) :
    N.choose a*(N-a).choose b=N.choose b*(N-b).choose a := by
  have ha := Nat.choose_mul (n := N) (k := a+b) (s := a) (by omega)
  have hb := Nat.choose_mul (n := N) (k := a+b) (s := b) (by omega)
  rw [show a+b-a=b by omega] at ha
  rw [show a+b-b=a by omega] at hb
  rw [← ha,← hb,Nat.choose_symm_add]

/-- Transposes drawing l ranks among labelled examples and drawing m calibration
positions among fixed ranks. This gives the exact normalization used in finite_audit.py. -/
theorem transpose_tail (m n l r : ℕ) (hl : l ≤ m+n) (hrm : r ≤ m) (hrl : r ≤ l) :
    (m+n).choose l * tailCount l (m+n-l) m r =
    (m+n).choose m * tailCount m n l r := by
  simp only [tailCount,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hjm : j ≤ m := by omega
  have hjl : j ≤ l := by omega
  rw [← mul_assoc,← mul_assoc,Nat.choose_mul hjl,Nat.choose_mul hjm,
    mul_assoc,mul_assoc]
  congr 1
  have h := swap_disjoint (m+n-j) (l-j) (m-j)
  rwa [show m+n-j-(l-j)=m+n-l by omega,show m+n-j-(m-j)=n by omega] at h

def firstRanks (l b : ℕ) : Finset (Ranks l b) :=
  (univ : Finset (Fin l)).disjSum (∅ : Finset (Fin b))

private theorem first_inter {l b : ℕ} (c : Finset (Ranks l b)) :
    ((firstRanks l b) ∩ c).card = c.toLeft.card := by
  have he : firstRanks l b ∩ c = c.toLeft.disjSum (∅ : Finset (Fin b)) := by
    ext i
    cases i <;> simp [firstRanks]
  simp [he]

/-- Conditional on a fixed ordered population of m calibration plus n held-out slots,
each uniform m-subset is one equiprobable split. The risky-split fraction is at most
tailCount m n (r+k) r / choose (m+n) (r+k), in denominator-cleared form.
The accepted set may depend arbitrarily on the split, subject to the two stated conditions. -/
theorem detector_bound (m n r k : ℕ) (hr : r ≤ m) (hk : k ≤ n)
    (accept : Finset (Ranks (r+k) (m+n-(r+k))) → Finset (Ranks (r+k) (m+n-(r+k))))
    (budget : ∀ c ∈ samples (r+k) (m+n-(r+k)) m, (accept c ∩ c).card ≤ r)
    (nested : ∀ c ∈ samples (r+k) (m+n-(r+k)) m,
      accept c ⊆ firstRanks (r+k) (m+n-(r+k)) ∨ firstRanks (r+k) (m+n-(r+k)) ⊆ accept c) :
    (m+n).choose (r+k) *
      ((samples (r+k) (m+n-(r+k)) m).filter fun c => k ≤ (accept c \ c).card).card ≤
      (m+n).choose m * tailCount m n (r+k) r := by
  rw [← transpose_tail m n (r+k) r (by omega) hr (by omega),
    ← favorable_card (r+k) (m+n-(r+k)) m r hr]
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro c hc
  obtain ⟨hc,hbad⟩ := mem_filter.mp hc
  apply mem_filter.mpr
  refine ⟨hc,?_⟩
  rw [← first_inter]
  apply prefix_crossing c (accept c) _ r k _ (nested c hc) (budget c hc) hbad
  simp [firstRanks]

#print axioms detector_bound

/-- With 405 calibration and 405 held-out background observations, 21 held-out hits
violate a strict 5% budget. Allowing six calibration hits clears the 1/200 audit
threshold, while seven already exceeds it in the sharp singleton-prefix calculation. -/
theorem digits_budget :
    200 * tailCount 405 405 27 6 ≤ Nat.choose 810 27 ∧
    Nat.choose 810 28 < 200 * tailCount 405 405 28 7 := by
  simp only [tailCount,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

#print axioms digits_budget
end RankAudit

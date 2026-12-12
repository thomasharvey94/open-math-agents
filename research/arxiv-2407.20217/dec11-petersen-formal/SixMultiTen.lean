import SixMultiTable
import SixMultiRelabel
import SixSimple
import RankSix
import LoopDominance

namespace OMA.S_arxiv_2407_20217.SixMulti
open Finset SixSimple ThreeSites

def Bounds (G : Network) : Prop :=
  count G 5 ≤ 210 ∧ count G 6 ≤ 363 ∧ count G 7 ≤ 309 ∧ count G 8 ≤ 163

theorem tested_bounds {G : Network} {w : ℕ} (hw : Represents G w) (test : Tested w) : Bounds G := by
  simpa only [Bounds,hw.count,Tested,fast_ok] using test

theorem transfer {G H : Network} (r : MultiGraphRelabel G H) (good : Bounds G) : Bounds H := by
  simpa only [Bounds,r.survivorCount_eq] using good

theorem ten_bounds {G : Network} (loopless : Loopless G) (ten : (support G).card = 10) : Bounds G := by
  obtain ⟨s,e,f,ne,⟨r⟩⟩ := classify_ten loopless ten
  exact transfer r (tested_bounds ((represents_table s).duplicate_word e f) (checked s e f ne))

theorem low (G : Network) (k : ℕ) (small : k < 5) : count G k = 0 := by
  classical
  unfold count
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S h
  obtain ⟨size,conn⟩ := mem_filter.mp h
  have hk := (mem_powersetCard.mp size).2
  have enough := PositiveChains.card_vertices_le_operating_edges S G conn
  rw [Fintype.card_fin] at enough
  omega

theorem upper (G : Network) (k : ℕ) : count G k ≤ (11 : ℕ).choose k := by
  classical
  simpa [count] using card_filter_le ((univ : State).powersetCard k) (ConnectedWith G)

theorem dominates {G : Network} (h : Bounds G) (s : Shape) (hs : s = 6 ∨ s = 8) :
    (∀ k ≤ 11, count G k ≤ count (rep s) k) ∧ count G 5 < count (rep s) 5 := by
  have numeric : ∀ t : Shape, t = 6 ∨ t = 8 →
      210 < (profile t).getD 5 0 ∧ 363 ≤ (profile t).getD 6 0 ∧
      309 ≤ (profile t).getD 7 0 ∧ 163 ≤ (profile t).getD 8 0 ∧
      ∀ k : Fin 12, 9 ≤ k.val → (11 : ℕ).choose k.val ≤ (profile t).getD k.val 0 := by decide
  obtain ⟨a,b,c,d,e⟩ := numeric s hs
  obtain ⟨h5,h6,h7,h8⟩ := h
  constructor
  · intro k hk
    rw [profile_checked s k hk]
    by_cases small : k < 5
    · rw [low G k small]; exact Nat.zero_le _
    by_cases large : 9 ≤ k
    · exact (upper G k).trans (e ⟨k,by omega⟩ large)
    have h : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact h5.trans a.le
    · exact h6.trans b
    · exact h7.trans c
    · exact h8.trans d
  · rw [profile_checked s 5 (by decide)]
    exact h5.trans_lt a

theorem improvement {G : Network} (h : Bounds G) : SmallDominance.better G (rep 8) := by
  obtain ⟨weak,strict⟩ := dominates h 8 (Or.inr rfl)
  exact ⟨weak,5,by decide,strict⟩

/-- H4 whenever at most one non-loop link is redundant as an unordered pair.
Loops are covered independently of the support size. -/
theorem dense_h4 (G : Network) (conn : ConnectedWith G univ)
    (dense : Loopless G → 10 ≤ (support G).card) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H univ ∧ SmallDominance.better G H := by
  by_cases loopless : Loopless G
  · have lo := dense loopless
    have hi := support_le G
    by_cases full : (support G).card = 11
    · exact simple_dominance G (simple_of_full loopless full)
    exact Or.inr ⟨rep 8,rep_connected 8,improvement (ten_bounds loopless (by omega))⟩
  · unfold Loopless at loopless
    push Not at loopless
    obtain ⟨i,h⟩ := loopless
    exact Or.inr (SmallDominance.strictly_better_of_loop (by decide) G conn i h)

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.dense_h4


import PairThreshold

namespace OMA.S_arxiv_2407_20217.Triples
open Finset CutShift PairDesign Filter
open scoped Topology
variable {n m : ℕ} {G H : MultiGraph n m}

noncomputable def cost3 (H : MultiGraph n m) (p : ℝ) :=
  ∑ j ∈ range 3, ((m.choose (j+4) : ℝ) - (successful H (j+4)).card) *
    p^(2-j) * (1-p)^(j+1)

theorem threshold3 (surplus : m = n+5) (large : 15 ≤ m)
    (r : Robust H) (two : (successful G 2).card = (successful H 2).card)
    (gap : (successful G 3).card < (successful H 3).card)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (safe : cost3 H p < p^3) :
    reliability G p < reliability H p := by
  obtain ⟨zero,one⟩ := resilience r large
  have c0 : ((successful G 0).card : ℝ) ≤ (successful H 0).card := by
    exact_mod_cast (show (successful G 0).card ≤ (successful H 0).card by
      simpa [zero] using max_count G 0)
  have c1 : ((successful G 1).card : ℝ) ≤ (successful H 1).card := by
    exact_mod_cast (show (successful G 1).card ≤ (successful H 1).card by
      simpa [one] using max_count G 1)
  have c3 : ((successful G 3).card : ℝ)+1 ≤ (successful H 3).card := by
    exact_mod_cast gap
  have diff : 0 < 1-p := sub_pos.mpr hp'
  let term (J : MultiGraph n m) (k : ℕ) :=
    ((successful J k).card : ℝ)*p^(6-k)*(1-p)^k
  have bound : (∑ j ∈ range 3, term G (j+4)) - (∑ j ∈ range 3, term H (j+4)) ≤
      cost3 H p * (1-p)^3 := by
    unfold cost3
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro j hj
    have c : ((successful G (j+4)).card : ℝ) ≤ m.choose (j+4) := by
      exact_mod_cast max_count G (j+4)
    unfold term
    rw [show 6-(j+4) = 2-j by omega]
    have power : (1-p)^(j+4) = (1-p)^(j+1)*(1-p)^3 := pow_add (1-p) (j+1) (3 : ℕ)
    rw [power]
    linarith only [mul_le_mul_of_nonneg_right c
      (show 0 ≤ p^(2-j)*(1-p)^(j+1)*(1-p)^3 by positivity)]
  have low : (∑ k ∈ range 4, term G k) + p^3*(1-p)^3 ≤ ∑ k ∈ range 4, term H k := by
    have a := mul_le_mul_of_nonneg_right c0 (show 0 ≤ p^6 by positivity)
    have b := mul_le_mul_of_nonneg_right c1 (show 0 ≤ p^5*(1-p) by positivity)
    have c := mul_le_mul_of_nonneg_right c3 (show 0 ≤ p^3*(1-p)^3 by positivity)
    simp only [sum_range_succ, sum_range_zero, term,two]
    norm_num
    linarith only [a,b,c]
  rw [seven_counts G surplus large,seven_counts H surplus large]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (∑ k ∈ range (4+3), term G k) < ∑ k ∈ range (4+3), term H k
  rw [sum_range_add,sum_range_add]
  simp only [Nat.add_comm 4]
  linarith only [bound,low,mul_lt_mul_of_pos_right safe (pow_pos diff 3)]

theorem threshold3_eventually (H : MultiGraph n m) :
    ∀ᶠ p in 𝓝 (1 : ℝ), cost3 H p < p^3 := by
  have cont : Continuous (fun p => p^3 - cost3 H p) := by unfold cost3; fun_prop
  have pos : 0 < (1:ℝ)^3 - cost3 H 1 := by simp [cost3]
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds pos)] with p hp
  exact sub_pos.mp hp

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.threshold3

import PhysicalPairs

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset CutShift Network Filter
open scoped Topology
variable {n m : ℕ} {G H : MultiGraph n m}

theorem max_count (G : MultiGraph n m) (k : ℕ) :
    (successful G k).card ≤ m.choose k := by
  classical
  have sub : successful G k ⊆ (univ : Finset (Fin m)).powersetCard k :=
    fun D hd => mem_powersetCard.mpr ⟨subset_univ _,(success.mp hd).1⟩
  simpa using card_le_card sub

theorem seven_counts (G : MultiGraph n m) (surplus : m = n+5) (large : 15 ≤ m) (p : ℝ) :
    reliability G p = p^(m-6) * ∑ k ∈ range 7,
      ((successful G k).card : ℝ)*p^(6-k)*(1-p)^k := by
  classical
  rw [reliability_of_failure_counts G (Equiv.refl (Fin m)) (fun k => (successful G k).card)
    (fun k => (label_count G (Equiv.refl (Fin m)) k).symm) p]
  have zero (k : ℕ) (hk : 6 < k) : successful G k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro D hd
    obtain ⟨size,ok⟩ := success.mp hd
    let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have need := PositiveChains.card_vertices_le_operating_edges _ G ok
    rw [Fintype.card_fin,card_compl,Fintype.card_fin,size] at need
    omega
  let F (k : ℕ) := ((successful G k).card : ℝ)*p^(m-k)*(1-p)^k
  calc
    _ = ∑ k ∈ range 7, F k := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ out
      have big : 6 < k := by simp at out; omega
      simp [F,zero k big]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      have bound := mem_range.mp hk
      unfold F
      rw [show m-k = m-6+(6-k) by omega,pow_add]
      ring

/-- A sufficient test using only the benchmark network, including its
three- through six-link outage counts. -/
noncomputable def tailCost (H : MultiGraph n m) (p : ℝ) :=
  ∑ j ∈ range 4, ((m.choose (j+3) : ℝ) - (successful H (j+3)).card) *
    p^(3-j) * (1-p)^(j+1)

private theorem resilience (r : Robust H) (large : 15 ≤ m) :
    (successful H 0).card = 1 ∧ (successful H 1).card = m := by
  have full : ConnectedWith H univ := extend_connected (subset_univ _) (r ⟨0,by omega⟩)
  have all (k : ℕ) (small : k ≤ 1) : successful H k = (univ : Finset (Fin m)).powersetCard k := by
    ext D
    simp only [success,mem_powersetCard,subset_univ,true_and,and_iff_left_iff_imp]
    intro h
    interval_cases k
    · rw [card_eq_zero.mp h,compl_empty]
      exact full
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      have eq : ({i} : Finset (Fin m))ᶜ = univ.erase i := by ext; simp
      rw [eq]
      exact r i
  simp [all 0 (by decide),all 1 (by decide)]

theorem threshold (surplus : m = n+5) (large : 15 ≤ m)
    (r : Robust H) (gap : (successful G 2).card < (successful H 2).card)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (safe : tailCost H p < p^4) :
    reliability G p < reliability H p := by
  obtain ⟨zero,one⟩ := resilience r large
  have c0 : ((successful G 0).card : ℝ) ≤ (successful H 0).card := by
    exact_mod_cast (show (successful G 0).card ≤ (successful H 0).card by
      simpa [zero] using max_count G 0)
  have c1 : ((successful G 1).card : ℝ) ≤ (successful H 1).card := by
    exact_mod_cast (show (successful G 1).card ≤ (successful H 1).card by
      simpa [one] using max_count G 1)
  have c2 : ((successful G 2).card : ℝ)+1 ≤ (successful H 2).card := by
    exact_mod_cast gap
  have diff : 0 < 1-p := sub_pos.mpr hp'
  let term (J : MultiGraph n m) (k : ℕ) :=
    ((successful J k).card : ℝ)*p^(6-k)*(1-p)^k
  have bound : (∑ j ∈ range 4, term G (j+3)) - (∑ j ∈ range 4, term H (j+3)) ≤
      tailCost H p * (1-p)^2 := by
    unfold tailCost
    rw [← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro j hj
    have c : ((successful G (j+3)).card : ℝ) ≤ m.choose (j+3) := by
      exact_mod_cast max_count G (j+3)
    unfold term
    rw [show 6-(j+3) = 3-j by omega]
    have power : (1-p)^(j+3) = (1-p)^(j+1)*(1-p)^2 := pow_add (1-p) (j+1) (2 : ℕ)
    rw [power]
    linarith only [mul_le_mul_of_nonneg_right c
      (show 0 ≤ p^(3-j)*(1-p)^(j+1)*(1-p)^2 by positivity)]
  have low : (∑ k ∈ range 3, term G k) + p^4*(1-p)^2 ≤ ∑ k ∈ range 3, term H k := by
    have a := mul_le_mul_of_nonneg_right c0 (show 0 ≤ p^6 by positivity)
    have b := mul_le_mul_of_nonneg_right c1 (show 0 ≤ p^5*(1-p) by positivity)
    have c := mul_le_mul_of_nonneg_right c2 (show 0 ≤ p^4*(1-p)^2 by positivity)
    simp only [sum_range_succ, sum_range_zero, term]
    norm_num
    linarith only [a,b,c]
  rw [seven_counts G surplus large,seven_counts H surplus large]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (∑ k ∈ range (3+4), term G k) < ∑ k ∈ range (3+4), term H k
  rw [sum_range_add,sum_range_add]
  simp only [Nat.add_comm 3]
  linarith only [bound,low,mul_lt_mul_of_pos_right safe (sq_pos_of_pos diff)]

theorem threshold_eventually (H : MultiGraph n m) :
    ∀ᶠ p in 𝓝 (1 : ℝ), tailCost H p < p^4 := by
  have cont : Continuous (fun p => p^4 - tailCost H p) := by unfold tailCost; fun_prop
  have pos : 0 < (1:ℝ)^4 - tailCost H 1 := by
    simp [tailCost]
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds pos)] with p hp
  exact sub_pos.mp hp

end OMA.S_arxiv_2407_20217.PairDesign

#print axioms OMA.S_arxiv_2407_20217.PairDesign.threshold

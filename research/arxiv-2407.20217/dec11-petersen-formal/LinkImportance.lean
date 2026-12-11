import NetworkStatement

namespace OMA.S_arxiv_2407_20217.LinkImportance

/-- Availability when the labeled links have independent, possibly different survival probabilities. -/
noncomputable def availability {n m} (G : MultiGraph n m) (p : Fin m → ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    if ConnectedWith G S then ∏ j : Fin m, (if j ∈ S then p j else 1-p j) else 0

theorem constant_eq {n m} (G : MultiGraph n m) (t : ℝ) :
    availability G (fun _ => t) = reliability G t := by
  classical
  unfold availability reliability
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : ConnectedWith G S
  · rw [if_pos h,if_pos h]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m)) (· ∈ S)]
    have keep : Finset.univ.filter (· ∈ S) = S := by ext j; simp
    have lost : Finset.univ.filter (· ∉ S) = Sᶜ := by ext j; simp
    rw [keep,lost]
    congr 1
    · calc
        _ = ∏ _j ∈ S, t := Finset.prod_congr rfl fun j hj => if_pos hj
        _ = _ := by simp
    · calc
        _ = ∏ _j ∈ Sᶜ, (1-t) := Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_compl.mp hj)
        _ = _ := by simp [Finset.card_compl]
  · simp [h]

/-- Setting the chosen physical link to arbitrary survival q interpolates the
availabilities with that link forced down and forced up. No division is required. -/
theorem availability_update {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m) (q : ℝ) :
    availability G (Function.update p i q) =
      (1-q) * availability G (Function.update p i 0) + q * availability G (Function.update p i 1) := by
  classical
  unfold availability
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : ConnectedWith G S
  · simp only [if_pos h]
    let term (s : ℝ) (j : Fin m) := if j ∈ S then Function.update p i s j else 1-Function.update p i s j
    let rest := ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (if j ∈ S then p j else 1-p j)
    have separate (s : ℝ) : ∏ j, term s j = (if i ∈ S then s else 1-s) * rest := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      unfold term
      rw [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    change (∏ j, term q j) = (1-q) * (∏ j, term 0 j) + q * (∏ j, term 1 j)
    rw [separate q,separate 0,separate 1]
    by_cases hi : i ∈ S <;> simp [hi]
  · simp [h]

/-- Exact gain for a single-link replacement in any fixed finite network. -/
theorem upgrade_gain {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m) (old new : ℝ) :
    availability G (Function.update p i new) - availability G (Function.update p i old) =
      (new-old) * (availability G (Function.update p i 1) - availability G (Function.update p i 0)) := by
  rw [availability_update G p i new,availability_update G p i old]
  ring

end OMA.S_arxiv_2407_20217.LinkImportance

#print axioms OMA.S_arxiv_2407_20217.LinkImportance.upgrade_gain

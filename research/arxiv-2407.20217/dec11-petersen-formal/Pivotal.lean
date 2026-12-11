import LinkImportance

namespace OMA.S_arxiv_2407_20217.LinkImportance

private noncomputable def otherWeight {m} (i : Fin m) (p : Fin m → ℝ) (S : Finset (Fin m)) :=
  ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (if j ∈ S then p j else 1-p j)

private theorem rest_insert {m} (i : Fin m) (p : Fin m → ℝ) (S : Finset (Fin m)) :
    otherWeight i p (insert i S) = otherWeight i p S := by
  unfold otherWeight
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

open Classical in
private theorem split_availability {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m) (q : ℝ) :
    availability G (Function.update p i q) =
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).erase i).powerset,
        ((if ConnectedWith G S then 1-q else 0) +
          (if ConnectedWith G (insert i S) then q else 0)) * otherWeight i p S := by
  classical
  let term (S : Finset (Fin m)) : ℝ := if ConnectedWith G S then
    ∏ j, (if j ∈ S then Function.update p i q j else 1-Function.update p i q j) else 0
  have factor (S : Finset (Fin m)) : term S =
      (if ConnectedWith G S then (if i ∈ S then q else 1-q) else 0) * otherWeight i p S := by
    unfold term
    by_cases h : ConnectedWith G S
    · rw [if_pos h,if_pos h,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    · simp [h]
  change ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, term S = _
  have split := Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ) term
  rw [Finset.insert_erase (Finset.mem_univ i)] at split
  rw [split,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hs
  have h : i ∉ S := fun hi => Finset.notMem_erase i _ ((Finset.mem_powerset.mp hs) hi)
  simp only [factor,if_neg h,Finset.mem_insert_self,if_true,rest_insert,add_mul]

private theorem insert_connected {n m} {G : MultiGraph n m} {S} (i : Fin m) (h : ConnectedWith G S) :
    ConnectedWith G (insert i S) := by
  intro a b
  have path := h a b
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨j,hj,ends⟩ := step
    exact ih.tail ⟨j,Finset.mem_insert_of_mem hj,ends⟩

open Classical in
/-- A link's sensitivity is exactly the probability that it is pivotal, computed
over states of the other physical links only. -/
theorem pivotal_probability {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m) :
    availability G (Function.update p i 1) - availability G (Function.update p i 0) =
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).erase i).powerset,
        if ConnectedWith G (insert i S) ∧ ¬ ConnectedWith G S then otherWeight i p S else 0 := by
  classical
  rw [split_availability,split_availability,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases good : ConnectedWith G S
  · simp [good, insert_connected i good]
  · by_cases repaired : ConnectedWith G (insert i S) <;> simp [good,repaired]

theorem sensitivity_nonneg {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ availability G (Function.update p i 1) - availability G (Function.update p i 0) := by
  classical
  rw [pivotal_probability]
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · exact Finset.prod_nonneg fun j _ => by split_ifs <;> have := hp j <;> linarith
  · exact le_rfl

private theorem total_weight {m} (i : Fin m) (p : Fin m → ℝ) :
    ∑ S ∈ ((Finset.univ : Finset (Fin m)).erase i).powerset, otherWeight i p S = 1 := by
  classical
  let A := (Finset.univ : Finset (Fin m)).erase i
  have part (S : Finset (Fin m)) (hs : S ⊆ A) :
      otherWeight i p S = (∏ j ∈ S, p j) * ∏ j ∈ A \ S, (1-p j) := by
    unfold otherWeight
    change ∏ j ∈ A, _ = _
    rw [← Finset.prod_filter_mul_prod_filter_not A (· ∈ S)]
    have hkeep : A.filter (· ∈ S) = S := by ext j; simp; exact fun hj => hs hj
    have hlose : A.filter (· ∉ S) = A \ S := by ext j; simp
    rw [hkeep,hlose]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => if_pos hj
    · exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_sdiff.mp hj).2
  calc
    _ = ∑ S ∈ A.powerset, (∏ j ∈ S, p j) * ∏ j ∈ A \ S, (1-p j) :=
      Finset.sum_congr rfl fun S hS => part S (Finset.mem_powerset.mp hS)
    _ = ∏ j ∈ A, (p j + (1-p j)) := (Finset.prod_add _ _ _).symm
    _ = 1 := by simp

theorem sensitivity_le_one {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    availability G (Function.update p i 1) - availability G (Function.update p i 0) ≤ 1 := by
  classical
  rw [pivotal_probability,← total_weight i p]
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ => by split_ifs <;> have := hp j <;> linarith

theorem sensitivity_pos_of_pivotal {n m} (G : MultiGraph n m) (p : Fin m → ℝ) (i : Fin m)
    (hp : ∀ j, 0 < p j ∧ p j < 1) (S : Finset (Fin m)) (hi : i ∉ S)
    (up : ConnectedWith G (insert i S)) (down : ¬ConnectedWith G S) :
    0 < availability G (Function.update p i 1) - availability G (Function.update p i 0) := by
  classical
  rw [pivotal_probability]
  have weight (T : Finset (Fin m)) : 0 < otherWeight i p T :=
    Finset.prod_pos fun j _ => by split_ifs <;> have := hp j <;> linarith
  apply Finset.sum_pos'
  · intro T _
    split_ifs
    · exact (weight T).le
    · exact le_rfl
  · refine ⟨S,Finset.mem_powerset.mpr ?_,?_⟩
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun eq => hi (eq ▸ hj),Finset.mem_univ _⟩
    · simp [up,down,weight]

end OMA.S_arxiv_2407_20217.LinkImportance

#print axioms OMA.S_arxiv_2407_20217.LinkImportance.pivotal_probability

import SurvivalBounds
import MinimalState

namespace OMA.S_arxiv_2407_20217.LinkImportance

/-- Every connected graph with at least two terminals has a strictly increasing
common-probability reliability curve on the entire closed unit interval. -/
theorem strict_rating {n m} (G : MultiGraph n m) (hn : 2 ≤ n) (conn : ConnectedWith G Finset.univ) :
    StrictMonoOn (reliability G) (Set.Icc 0 1) := by
  classical
  obtain ⟨S,up,essential⟩ := exists_minimal_connected G conn
  obtain ⟨i,hi⟩ := connected_state_nonempty hn up
  intro p hp q hq hpq
  let t := (p+q)/2
  have pt : p < t := by dsimp [t]; linarith
  have tq : t < q := by dsimp [t]; linarith
  have ht : 0 < t ∧ t < 1 := ⟨lt_of_le_of_lt hp.1 pt,lt_of_lt_of_le tq hq.2⟩
  let mid : Fin m → ℝ := fun _ => t
  let high := Function.update mid i q
  have pivotal := sensitivity_pos_of_pivotal G mid i (fun _ => ht) (S.erase i)
    (Finset.notMem_erase i S) (by simpa [Finset.insert_erase hi] using up) (essential i hi)
  have gain := upgrade_gain G mid i t q
  have keep : Function.update mid i t = mid := by
    funext j
    by_cases h : j = i <;> simp [h,mid,Function.update_of_ne]
  rw [keep] at gain
  have rise : availability G mid < availability G high :=
    sub_pos.mp (gain.symm ▸ mul_pos (sub_pos.mpr tq) pivotal)
  have lb := guaranteed_by_rating G p mid hp.1 (fun _ => ⟨pt.le,ht.2.le⟩)
  have upper (j : Fin m) : 0 ≤ high j ∧ high j ≤ q ∧ q ≤ 1 := by
    by_cases h : j = i
    · subst j; simp [high,hq.1,hq.2]
    · simpa [high,h,mid] using And.intro ht.1.le (And.intro tq.le hq.2)
  have ub := (availability_bounds G high (fun _ => q) upper).1
  rw [constant_eq] at ub
  exact lt_of_le_of_lt lb (lt_of_lt_of_le rise ub)

private theorem rating_zero {n m} (G : MultiGraph n m) (hn : 2 ≤ n) : reliability G 0 = 0 := by
  classical
  rw [← constant_eq]
  unfold availability
  apply Finset.sum_eq_zero
  intro S _
  by_cases connected : ConnectedWith G S
  · rw [if_pos connected]
    obtain ⟨i,hi⟩ := connected_state_nonempty hn connected
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · simp [connected]

private theorem rating_one {n m} (G : MultiGraph n m) (conn : ConnectedWith G Finset.univ) :
    reliability G 1 = 1 := by
  classical
  rw [← constant_eq]
  unfold availability
  rw [Finset.sum_eq_single Finset.univ]
  · simp [conn]
  · intro S _ ne
    obtain ⟨i,hi⟩ : ∃ i : Fin m, i ∉ S := by
      by_contra! h; exact ne (Finset.eq_univ_of_forall h)
    by_cases connected : ConnectedWith G S
    · rw [if_pos connected]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · simp [connected]
  · simp

/-- Every service target between zero and one corresponds to exactly one
common physical-link survival rating in a fixed connected nontrivial network. -/
theorem unique_rating {n m} (G : MultiGraph n m) (hn : 2 ≤ n) (conn : ConnectedWith G Finset.univ)
    (target : ℝ) (valid : target ∈ Set.Icc 0 1) :
    ∃! r : ℝ, r ∈ Set.Icc 0 1 ∧ reliability G r = target := by
  classical
  have continuous : Continuous (reliability G) := by
    unfold reliability
    apply continuous_finsetSum
    intro S _
    by_cases h : ConnectedWith G S <;> simp [h] <;> fun_prop
  have endpoints : target ∈ Set.Icc (reliability G 0) (reliability G 1) := by
    rwa [rating_zero G hn,rating_one G conn]
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) continuous.continuousOn endpoints
  refine ⟨r,⟨hr,eq⟩,?_⟩
  intro q hq
  exact (strict_rating G hn conn).injOn hq.1 hr (hq.2.trans eq.symm)

end OMA.S_arxiv_2407_20217.LinkImportance

#print axioms OMA.S_arxiv_2407_20217.LinkImportance.strict_rating
#print axioms OMA.S_arxiv_2407_20217.LinkImportance.unique_rating

import FourPartitions
import FourArithmetic

namespace OMA.S_arxiv_2407_20217.FourSites

private theorem score_agrees (G : MultiGraph 4 9) (k : ℕ) :
    ThreeSites.count G k = score (mult G 0) (mult G 1) (mult G 2) (mult G 3)
      (mult G 4) (mult G 5) (mult G 6) k := by
  let c := mult G
  have h := count_identity G k
  -- Express the finite support sum at each partition by the explicit sum of its cells.
  have maskCells : ∀ j : Fin 7, permits (bipMask j) =
      (![{3,4,5,6},{1,2,5,6},{0,2,4,6},{0,1,3,6},{0,5,6},{1,4,6},{2,3,6}] :
        Fin 7 → Finset (Fin 7)) j := by decide
  have singletonCells : ∀ j : Fin 6, permits (2^j.val) = {j.castSucc,6} := by decide
  have phase (j : Fin 7) : inside c (bipMask j) = c 6 +
      (![c 3+c 4+c 5,c 1+c 2+c 5,c 0+c 2+c 4,c 0+c 1+c 3,
         c 0+c 5,c 1+c 4,c 2+c 3] : Fin 7 → ℕ) j := by
    unfold inside
    rw [maskCells]
    fin_cases j <;> simp [Nat.add_comm,Nat.add_assoc]
  have mono (j : Fin 6) : inside c (2^j.val) = c 6+c j.castSucc := by
    unfold inside
    rw [singletonCells]
    have ne : j.castSucc ≠ 6 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [ne,Nat.add_comm]
  have empty : inside c 0 = c 6 := by
    have h₀ : permits 0 = {6} := by decide
    simp [inside,h₀]
  change ThreeSites.count G k + (∑ j : Fin 7, (inside c (bipMask j)).choose k) +
    6*(inside c 0).choose k = (9 : ℕ).choose k + 2*∑ j : Fin 6, (inside c (2^j.val)).choose k at h
  simp only [phase,mono,empty,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at h
  change ThreeSites.count G k = score (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) k
  unfold score
  dsimp at h ⊢
  omega

private def target : MultiGraph 4 9 := fun i =>
  pair ((![0,0,1,2,3,3,4,5,5] : Fin 9 → Fin 6) i)

private theorem benchmark (k : Fin 10) : ThreeSites.count target k = profile k := by
  rw [score_agrees]
  revert k
  decide

private theorem target_connected : ConnectedWith target Finset.univ := by
  by_contra h
  have zero : ThreeSites.count target 9 = 0 := by
    classical
    unfold ThreeSites.count
    have eq : (Finset.univ : Finset (Fin 9)).powersetCard 9 = {Finset.univ} := by
      have := Finset.powersetCard_self (Finset.univ : Finset (Fin 9))
      simpa using this
    simp [eq,h]
  have pos := benchmark 9
  exact (by decide : (0 : ℕ) ≠ 1) (zero.symm.trans pos)

theorem four_witness (G : MultiGraph 4 9) (bad : ¬ pathPattern (mult G)) :
    ∃ H : MultiGraph 4 9, ConnectedWith H Finset.univ ∧
      (∀ k ≤ 9, ThreeSites.count G k ≤ ThreeSites.count H k) ∧
      ThreeSites.count G 3 < ThreeSites.count H 3 := by
  let c := mult G
  have sum := sum_mult G
  change ∑ i, c i = 9 at sum
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at sum
  change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) = 9 at sum
  have data := finite_comparison (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (by omega)
  have vec : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6] : Fin 7 → ℕ) = c := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨weak,structureOf⟩ := data
  rw [vec] at structureOf
  have strict : score (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) 3 < 51 :=
    lt_of_not_ge (fun bound => bad (structureOf bound))
  refine ⟨target,target_connected,?_,?_⟩
  · intro k hk
    let j : Fin 10 := ⟨k,by omega⟩
    change ThreeSites.count G j.val ≤ ThreeSites.count target j.val
    rw [score_agrees,benchmark]
    exact weak j
  · rw [score_agrees]
    exact strict.trans_eq (benchmark 3).symm

theorem optimal_pathPattern (p : ℝ) (hp : 0 < p) (hp' : p < 1) (G : MultiGraph 4 9)
    (best : ∀ H : MultiGraph 4 9, ConnectedWith H Finset.univ →
      reliability H p ≤ reliability G p) : pathPattern (mult G) := by
  by_contra bad
  obtain ⟨H,hc,hle,hlt⟩ := four_witness G bad
  apply (best H hc).not_gt
  rw [ThreeSites.reliability_by_surviving_count,ThreeSites.reliability_by_surviving_count]
  apply Finset.sum_lt_sum
  · intro k hk
    have hkr := Finset.mem_range.mp hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle k (by omega)) (by positivity)
  · exact ⟨3,by decide,mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by positivity)⟩

end OMA.S_arxiv_2407_20217.FourSites

#print axioms OMA.S_arxiv_2407_20217.FourSites.optimal_pathPattern

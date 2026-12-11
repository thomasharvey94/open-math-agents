import FivePartitions
import FiveArithmetic

namespace OMA.S_arxiv_2407_20217.FiveSites

open Arithmetic

private theorem two_values (c : Fin 11 → ℕ) (w : ℕ → ℕ) :
    (∑ j : Fin 15, w (inside c (bipMask j))) = Arithmetic.two w (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) := by
  have cells : ∀ j : Fin 15, permits (bipMask j) =
      (![{0,1,2,4,5,7,10},{3,4,5,7,10},{1,2,6,7,10},{0,3,6,7,10},{0,2,5,8,10},{1,3,5,8,10},{2,4,6,8,10},{0,1,3,4,6,8,10},{0,1,4,9,10},{2,3,4,9,10},{1,5,6,9,10},{0,2,3,5,6,9,10},{0,7,8,9,10},{1,2,3,7,8,9,10},{4,5,6,7,8,9,10}] : Fin 15 → Finset (Fin 11)) j := by decide
  have eq (j : Fin 15) : inside c (bipMask j) =
      (![c 10+(c 0+c 1+c 2+c 4+c 5+c 7),c 10+(c 3+c 4+c 5+c 7),c 10+(c 1+c 2+c 6+c 7),c 10+(c 0+c 3+c 6+c 7),c 10+(c 0+c 2+c 5+c 8),c 10+(c 1+c 3+c 5+c 8),c 10+(c 2+c 4+c 6+c 8),c 10+(c 0+c 1+c 3+c 4+c 6+c 8),c 10+(c 0+c 1+c 4+c 9),c 10+(c 2+c 3+c 4+c 9),c 10+(c 1+c 5+c 6+c 9),c 10+(c 0+c 2+c 3+c 5+c 6+c 9),c 10+(c 0+c 7+c 8+c 9),c 10+(c 1+c 2+c 3+c 7+c 8+c 9),c 10+(c 4+c 5+c 6+c 7+c 8+c 9)] : Fin 15 → ℕ) j := by
    unfold inside
    rw [cells]
    fin_cases j <;> simp [Nat.add_comm,Nat.add_assoc]
  simp only [eq,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
  unfold Arithmetic.two
  dsimp
  ac_rfl

private theorem three_values (c : Fin 11 → ℕ) (w : ℕ → ℕ) :
    (∑ j : Fin 25, w (inside c (triMask j))) = Arithmetic.three w (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) := by
  have cells : ∀ j : Fin 25, permits (triMask j) =
      (![{0,1,4,10},{2,4,10},{3,4,10},{1,5,10},{0,2,5,10},{3,5,10},{1,6,10},{2,6,10},{0,3,6,10},{0,7,10},{1,2,7,10},{3,7,10},{4,5,7,10},{6,7,10},{0,8,10},{2,8,10},{1,3,8,10},{5,8,10},{4,6,8,10},{0,9,10},{1,9,10},{2,3,9,10},{4,9,10},{5,6,9,10},{7,8,9,10}] : Fin 25 → Finset (Fin 11)) j := by decide
  have eq (j : Fin 25) : inside c (triMask j) =
      (![c 10+(c 0+c 1+c 4),c 10+(c 2+c 4),c 10+(c 3+c 4),c 10+(c 1+c 5),c 10+(c 0+c 2+c 5),c 10+(c 3+c 5),c 10+(c 1+c 6),c 10+(c 2+c 6),c 10+(c 0+c 3+c 6),c 10+(c 0+c 7),c 10+(c 1+c 2+c 7),c 10+(c 3+c 7),c 10+(c 4+c 5+c 7),c 10+(c 6+c 7),c 10+(c 0+c 8),c 10+(c 2+c 8),c 10+(c 1+c 3+c 8),c 10+(c 5+c 8),c 10+(c 4+c 6+c 8),c 10+(c 0+c 9),c 10+(c 1+c 9),c 10+(c 2+c 3+c 9),c 10+(c 4+c 9),c 10+(c 5+c 6+c 9),c 10+(c 7+c 8+c 9)] : Fin 25 → ℕ) j := by
    unfold inside
    rw [cells]
    fin_cases j <;> simp [Nat.add_comm,Nat.add_assoc]
  simp only [eq,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
  unfold Arithmetic.three
  dsimp
  ac_rfl

private theorem four_values (c : Fin 11 → ℕ) (w : ℕ → ℕ) :
    (∑ j : Fin 10, w (inside c (2^j.val))) = Arithmetic.four w (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) := by
  have cells : ∀ j : Fin 10, permits (2^j.val) =
      (![{0,10},{1,10},{2,10},{3,10},{4,10},{5,10},{6,10},{7,10},{8,10},{9,10}] : Fin 10 → Finset (Fin 11)) j := by decide
  have eq (j : Fin 10) : inside c (2^j.val) =
      (![c 10+(c 0),c 10+(c 1),c 10+(c 2),c 10+(c 3),c 10+(c 4),c 10+(c 5),c 10+(c 6),c 10+(c 7),c 10+(c 8),c 10+(c 9)] : Fin 10 → ℕ) j := by
    unfold inside
    rw [cells]
    fin_cases j <;> simp [Nat.add_comm,Nat.add_assoc]
  simp only [eq,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
  unfold Arithmetic.four
  dsimp
  ac_rfl

private theorem exact_terms (G : MultiGraph 5 10) (k : ℕ) :
    ThreeSites.count G k + Arithmetic.two (fun n => n.choose k) (mult G 0) (mult G 1) (mult G 2) (mult G 3) (mult G 4) (mult G 5) (mult G 6) (mult G 7) (mult G 8) (mult G 9) (mult G 10) +
      6*Arithmetic.four (fun n => n.choose k) (mult G 0) (mult G 1) (mult G 2) (mult G 3) (mult G 4) (mult G 5) (mult G 6) (mult G 7) (mult G 8) (mult G 9) (mult G 10) =
      (10 : ℕ).choose k + 2*Arithmetic.three (fun n => n.choose k) (mult G 0) (mult G 1) (mult G 2) (mult G 3) (mult G 4) (mult G 5) (mult G 6) (mult G 7) (mult G 8) (mult G 9) (mult G 10) + 24*(mult G 10).choose k := by
  have zero : permits 0 = {10} := by decide
  have empty : inside (mult G) 0 = mult G 10 := by simp [inside,zero]
  simpa only [empty, ←two_values,←three_values,←four_values] using count_identity G k

/-- Base 256 has room for every coefficient checked here, since even the largest
binomial coefficient of order ten is only 252. -/
theorem count_packed (G : MultiGraph 5 10) :
    Arithmetic.packed Arithmetic.lookup (mult G 0) (mult G 1) (mult G 2) (mult G 3) (mult G 4) (mult G 5) (mult G 6) (mult G 7) (mult G 8) (mult G 9) (mult G 10) =
      ThreeSites.count G 4+256*ThreeSites.count G 5+65536*ThreeSites.count G 6 := by
  let c := mult G
  have total := sum_mult G
  change ∑ i, c i = 10 at total
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at total
  change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + (c 6 + (c 7 + (c 8 + (c 9 + (c 10)))))))))) = 10 at total
  have h4 := exact_terms G 4
  have h5 := exact_terms G 5
  have h6 := exact_terms G 6
  change Arithmetic.packed Arithmetic.lookup (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) = _
  unfold Arithmetic.packed Arithmetic.two Arithmetic.three Arithmetic.four
  simp (disch := omega) only [Arithmetic.lookup_ok]
  simp only [Arithmetic.two,Arithmetic.three,Arithmetic.four] at h4 h5 h6
  dsimp only [Arithmetic.weight,c] at *
  omega

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.count_packed

import Pascal

namespace OMA.S_mo_462058.Fold
open Finset

def coeff (n i : ℕ) : ℤ := (n.choose i : ℤ)^2

theorem quadruple (n i : ℕ) (outside : 3*(i+1) ≤ n) : 4*coeff n i ≤ coeff n (i+1) := by
  have size : 2*n.choose i ≤ n.choose (i+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < i+1 by omega)
    rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have bound : 2*(n.choose i : ℤ) ≤ n.choose (i+1) := by exact_mod_cast size
  unfold coeff
  nlinarith [mul_self_le_mul_self (by positivity) bound]

/-- In the outer third of a diagonal shell, one additional occupied pixel
outweighs any changes on all earlier reflected pairs combined. -/
theorem dominates (n k : ℕ) (outside : 3*k ≤ n) :
    2*(∑ i ∈ range k, coeff n i) < coeff n k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    rw [sum_range_succ]
    have x := quadruple n k outside
    have y := ih (by omega)
    have z : 0 ≤ coeff n k := sq_nonneg _
    omega

theorem decode (n k : ℕ) (c : ℕ → ℤ) (outside : 3*k ≤ n)
    (small : ∀ i ≤ k, -2 ≤ c i ∧ c i ≤ 2)
    (zero : (∑ i ∈ range (k+1), coeff n i * c i) = 0) :
    ∀ i ≤ k, c i = 0 := by
  have last (j : ℕ) (o : 3*j ≤ n) (b : ∀ i ≤ j, -2 ≤ c i ∧ c i ≤ 2)
      (z : (∑ i ∈ range (j+1), coeff n i * c i) = 0) : c j = 0 := by
    have upper : (∑ i ∈ range j, coeff n i*c i) ≤ 2*(∑ i ∈ range j, coeff n i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (b i (Nat.le_of_lt (mem_range.mp hi))).2 (sq_nonneg _)
    have lower : -2*(∑ i ∈ range j, coeff n i) ≤ ∑ i ∈ range j, coeff n i*c i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_comm (-2 : ℤ)]
      exact mul_le_mul_of_nonneg_left (b i (Nat.le_of_lt (mem_range.mp hi))).1 (sq_nonneg _)
    rw [sum_range_succ] at z
    have dominant := dominates n j o
    have nonneg : 0 ≤ coeff n j := sq_nonneg _
    rcases lt_trichotomy (c j) 0 with neg|eq|pos
    · have := mul_le_mul_of_nonneg_left (show c j ≤ -1 by omega) nonneg
      omega
    · exact eq
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ c j by omega) nonneg
      omega
  induction k with
  | zero => intro i hi; rw [show i=0 by omega]; exact last _ outside small zero
  | succ k ih =>
    have z := last _ outside small zero
    rw [sum_range_succ,z,mul_zero,add_zero] at zero
    intro i hi
    rcases lt_or_eq_of_le hi with lt|eq
    · exact ih (by omega) (fun j hj => small j (by omega)) zero i (by omega)
    · exact eq.symm ▸ z

theorem fold_sum (n k : ℕ) (c : ℕ → ℤ) (apart : 2*k < n)
    (symm : ∀ i ≤ n, c (n-i) = c i)
    (central : ∀ i ≤ n, k < i → k < n-i → c i = 0) :
    (∑ i ∈ range (n+1), coeff n i*c i) =
      2*(∑ i ∈ range (k+1), coeff n i*c i) := by
  let f := fun i => if i ≤ k then coeff n i*c i else 0
  have half : (∑ i ∈ range (n+1), f i) = ∑ i ∈ range (k+1), coeff n i*c i := by
    have sub : range (k+1) ⊆ range (n+1) := range_mono (by omega)
    rw [← sum_subset sub (f := f) (by
      intro i _ hi
      simp only [mem_range] at hi
      exact if_neg (by omega : ¬ i ≤ k))]
    apply sum_congr rfl
    intro i hi
    exact if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  have flip : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa using sum_range_reflect f (n+1)
  rw [← half,two_mul]
  calc
    _ = ∑ i ∈ range (n+1), (f i + f (n-i)) := by
      apply sum_congr rfl
      intro i hi
      have bound := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold f
      rw [symm i bound,show coeff n (n-i) = coeff n i by simp only [coeff,Nat.choose_symm bound]]
      by_cases left : i ≤ k
      · simp [left,show ¬ n-i ≤ k by omega]
      by_cases right : n-i ≤ k
      · simp [left,right]
      simp [left,right,central i bound (by omega) (by omega)]
    _ = _ := by rw [sum_add_distrib,flip]

end OMA.S_mo_462058.Fold

import Wedge

namespace OMA.S_mo_462058.Fold

open Finset

/-- Digits represent differences in the number of occupied pixels in one
reflection orbit. At a diagonal pixel the profile counts the pixel twice. -/
def orbitDigit (n : ℕ) (c : ℕ → ℤ) (i : ℕ) :=
  if 2*i = n then c i / 2 else c i

theorem half_weighted (n : ℕ) (w : ℕ → ℤ) (sw : ∀ i ≤ n, w (n-i) = w i) (c : ℕ → ℤ)
    (symm : ∀ i ≤ n, c (n-i) = c i) (center : ∀ i, 2*i = n → 2*(c i / 2) = c i) :
    (∑ i ∈ range (n+1), w i * c i) =
    2*(∑ i ∈ range (n/2+1), w i * orbitDigit n c i) := by
  let f i := if i ≤ n/2 then w i * orbitDigit n c i else 0
  have half : (∑ i ∈ range (n+1), f i) =
      ∑ i ∈ range (n/2+1), w i * orbitDigit n c i := by
    have sub : range (n/2+1) ⊆ range (n+1) := range_mono (by omega)
    rw [← sum_subset sub (f := f) (by
      intro i _ hi
      simp only [mem_range] at hi
      exact if_neg (by omega : ¬ i ≤ n/2))]
    apply sum_congr rfl
    intro i hi
    exact if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  have flip : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa using sum_range_reflect f (n+1)
  rw [← half,two_mul]
  nth_rw 2 [← flip]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases mid : 2*i = n
  · rw [show n-i=i by omega]
    simp only [f,show i ≤ n/2 by omega,if_true,orbitDigit,mid]
    rw [← mul_add,← two_mul,center _ mid]
  · have c' : w (n-i) = w i := sw i le
    simp only [f,orbitDigit,c',symm i le]
    split_ifs <;> omega

theorem half_shell (n : ℕ) (c : ℕ → ℤ)
    (symm : ∀ i ≤ n, c (n-i) = c i) (center : ∀ i, 2*i = n → 2*(c i / 2) = c i) :
    (∑ i ∈ range (n+1), coeff n i * c i) =
    2*(∑ i ∈ range (n/2+1), coeff n i * orbitDigit n c i) :=
  half_weighted n (coeff n) (fun i le => by simp only [coeff,Nat.choose_symm le]) c symm center

/-- An absolute bound on what digits below index k can contribute. -/
def room (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => room n k + 2*coeff n k

def clearShell (n : ℕ) : ℕ → ℤ → Bool → Bool
  | 0,t,clean => t != 0 || clean
  | k+1,t,clean =>
    if room n (k+1) < |t| then true
    else ([-2,-1,0,1,2] : List ℤ).all fun d =>
      clearShell n k (t - coeff n k * d) (clean && d == 0)

theorem within_room (n k : ℕ) (d : ℕ → ℤ) (small : ∀ i, -2 ≤ d i ∧ d i ≤ 2) :
    |∑ i ∈ range k, coeff n i * d i| ≤ room n k := by
  induction k with
  | zero => simp [room]
  | succ k ih =>
    have below := mul_le_mul_of_nonneg_left (small k).1 (show 0 ≤ coeff n k from sq_nonneg _)
    have above := mul_le_mul_of_nonneg_left (small k).2 (show 0 ≤ coeff n k from sq_nonneg _)
    rw [sum_range_succ,room]
    rw [abs_le] at ih ⊢
    simp only [mul_neg,mul_comm _ (2 : ℤ)] at below above
    omega

theorem clear_sound (n k : ℕ) (d : ℕ → ℤ) (small : ∀ i, -2 ≤ d i ∧ d i ≤ 2)
    (t : ℤ) (clean : Bool) (checked : clearShell n k t clean = true)
    (sum : (∑ i ∈ range k, coeff n i * d i) = t) :
    clean = true ∧ ∀ i < k, d i = 0 := by
  induction k generalizing t clean with
  | zero =>
    subst t
    simpa [clearShell] using checked
  | succ k ih =>
    have ht := within_room n (k+1) d small
    rw [sum] at ht
    rw [clearShell,if_neg (not_lt.mpr ht),List.all_eq_true] at checked
    have member : d k ∈ ([-2,-1,0,1,2] : List ℤ) := by
      have := small k
      simp
      omega
    rw [sum_range_succ] at sum
    have ok := ih _ _ (checked (d k) member) (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨ok.1.1,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact ok.2 i lt
    · exact eq.symm ▸ ok.1.2

def canDecode (n : ℕ) := clearShell n (n/2+1) 0 true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem small_shells : ∀ n ∈ List.range 14, canDecode n = true := by
  decide +kernel

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.small_shells

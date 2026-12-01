import Mathlib

/-! A positive coefficient formula for MathOverflow 212518. In a binary
word, track the number of ones and twice the number of runs of ones,
subtracting one when the final bit is one. -/
namespace Bivariate212518

open Finset

variable {R : Type*} [CommRing R]

def weighted (n : ℕ) (f : ℕ → R) : R :=
  ∑ r ∈ range (n+1), (n.choose r : R) * f r

lemma weighted_zero (f : ℕ → R) : weighted 0 f = f 0 := by simp [weighted]

lemma weighted_add (n : ℕ) (f g : ℕ → R) :
    weighted n (fun i => f i + g i) = weighted n f + weighted n g := by
  simp [weighted, mul_add, sum_add_distrib]

lemma weighted_mul (n : ℕ) (t : R) (f : ℕ → R) :
    weighted n (fun i => t*f i) = t * weighted n f := by
  simp only [weighted,mul_sum]
  apply sum_congr rfl; intro i hi; ring

lemma weighted_succ (n : ℕ) (f : ℕ → R) :
    weighted (n+1) f = weighted n f + weighted n (fun i => f (i+1)) := by
  have tail : (∑ i ∈ range (n+1), (n.choose (i+1) : R) * f (i+1)) + f 0 = weighted n f := by
    calc _ = ∑ i ∈ range (n+1+1), (n.choose i : R) * f i := by
                conv_rhs => rw [sum_range_succ']
                simp
         _ = weighted n f := by rw [sum_range_succ]; simp [weighted]
  unfold weighted
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  unfold weighted at tail
  linear_combination tail

/-- Ending in zero; the empty word belongs to this state. The two indices
count zeros and ones. -/
def endZero (z : R) (i : ℕ) : ℕ → R
  | 0 => 1
  | q+1 => z^(q+3) * weighted q (fun r => (i.choose (r+1) : R) * (z^2)^r)

/-- Ending in one, with the same indices. -/
def endOne (z : R) (i : ℕ) : ℕ → R
  | 0 => 0
  | q+1 => z^(q+2) * weighted q (fun r => (i.choose r : R) * (z^2)^r)

lemma extend_zero (z : R) (i q : ℕ) :
    endZero z (i+1) q = endZero z i q + z * endOne z i q := by
  cases q with
  | zero => simp [endZero,endOne]
  | succ q =>
    simp only [endZero,endOne]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, weighted_add]
    ring

lemma extend_one (z : R) (i q : ℕ) :
    endOne z i (q+1) = z^2*endZero z i q + z*endOne z i q := by
  cases q with
  | zero => simp [endZero,endOne,weighted_zero]
  | succ q =>
    simp only [endZero,endOne]
    rw [weighted_succ]
    have h (r : ℕ) : (i.choose (r+1) : R) * (z^2)^(r+1) =
        z^2 * ((i.choose (r+1) : R) * (z^2)^r) := by rw [pow_succ]; ring
    simp only [h, weighted_mul]
    ring

def A (z : R) (n : ℕ) := ∑ p ∈ antidiagonal n, endZero z p.1 p.2
def B (z : R) (n : ℕ) := ∑ p ∈ antidiagonal n, endOne z p.1 p.2

lemma A_next (z : R) (n : ℕ) : A z (n+1) = A z n + z*B z n := by
  unfold A B
  rw [Finset.Nat.sum_antidiagonal_succ]
  have zero_edge : endZero z 0 (n+1) = 0 := by simp [endZero,weighted]
  simp only [zero_edge,zero_add,extend_zero,sum_add_distrib,mul_sum]

lemma B_next (z : R) (n : ℕ) : B z (n+1) = z^2*A z n + z*B z n := by
  unfold A B
  rw [Finset.Nat.sum_antidiagonal_succ']
  have zero_edge : endOne z (n+1) 0 = 0 := rfl
  simp only [zero_edge,zero_add,extend_one,sum_add_distrib,mul_sum]

theorem positive_formula (z : R) (P : ℕ → R) (h0 : P 0 = 1) (h1 : P 1 = 1+z^2)
    (h : ∀ n, P (n+2) = (1+z)*P (n+1) + (z^3-z)*P n) (n : ℕ) :
    P n = A z n + B z n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [A,B,endZero,endOne] using h0
  | one => rw [h1,A_next,B_next]; simp [A,B,endZero,endOne]
  | more n h₀ h₁ =>
    rw [h,h₀,h₁,A_next z (n+1),B_next z (n+1),A_next z n,B_next z n]; ring

end Bivariate212518

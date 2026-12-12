import SixMultiWord

/-! Count the state bits for each survivor count with modular arithmetic.
Each 16th bit is a digit in base 65536. Reducing modulo 65535 sums those digits
exactly, because there are at most 128 of them. -/
namespace OMA.S_arxiv_2407_20217.SixMulti
open Finset
open PetersenCounts (tally join)

def bit (w i : ℕ) : ℕ := if w.testBit i then 1 else 0

private theorem one_test (i : ℕ) (ne : i ≠ 0) : Nat.testBit 1 i = false := by
  rw [show (1 : ℕ) = 2^0 from rfl,Nat.testBit_two_pow]
  simp [ne,Ne.symm ne]

def weightMask : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 0
  | d+1, k+1 => if d < k then 0 else join d (weightMask d (k+1)) (weightMask d k)

theorem tally_mask (d k w : ℕ) :
    tally d k w = ∑ i ∈ range (2^d), bit (w &&& weightMask d k) i := by
  induction d generalizing k w with
  | zero =>
    cases k <;> rw [tally,weightMask,pow_zero,sum_range_one] <;> simp [bit]
  | succ d ih =>
    cases k with
    | zero =>
      rw [tally,weightMask,sum_eq_single 0]
      · simp [bit]
      · intro i _ hi
        simp only [bit,Nat.testBit_and,one_test i hi,Bool.and_false]
        simp
      · simp
    | succ k =>
      rw [tally,weightMask]
      split
      · simp [bit]
      · rw [pow_succ,Nat.mul_two,sum_range_add,ih,ih]
        congr 1
        · apply sum_congr rfl
          intro i hi
          have h := mem_range.mp hi
          simp [bit,Nat.testBit_and,join,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)),h]
        · apply sum_congr rfl
          intro i hi
          rw [Nat.add_comm]
          simp [bit,Nat.testBit_and,join,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)),
            Nat.testBit_shiftRight,Nat.add_comm]

def spaced : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^16 * spaced m + 1

private theorem split_mask (w m : ℕ) :
    w &&& spaced (m+1) = 2^16 * ((w >>> 16) &&& spaced m) + bit w 0 := by
  have h : bit w 0 < 2^16 := by unfold bit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [spaced,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
    Nat.testBit_two_pow_mul_add _ h]
  by_cases small : i < 16
  · by_cases zero : i = 0
    · subst i; cases b : w.testBit 0 <;> simp [bit,b]
    · cases b : w.testBit 0 <;> simp [small,bit,b,one_test i zero]
  · have ge : 16 ≤ i := by omega
    simp [small,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_sub_of_le ge]

private theorem column_bound (w m : ℕ) :
    ∑ i ∈ range m, bit w (i*16) ≤ m := by
  calc
    _ ≤ ∑ _ ∈ range m, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      unfold bit
      split <;> decide
    _ = _ := by simp

theorem column (w m : ℕ) (hm : m ≤ 128) :
    (w &&& spaced m) % 65535 = ∑ i ∈ range m, bit w (i*16) := by
  induction m generalizing w with
  | zero => simp [spaced]
  | succ m ih =>
    rw [split_mask,Nat.add_mod,Nat.mul_mod,ih _ (by omega)]
    have b : bit w 0 < 65535 := by unfold bit; split <;> decide
    have h := column_bound (w >>> 16) m
    have eq : 2^16 % (65535 : ℕ) = 1 := by decide
    have small : (∑ i ∈ range m, bit (w >>> 16) (i*16)) < 65535 := by omega
    rw [eq,one_mul,Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt b]
    have b' : bit w 0 ≤ 1 := by unfold bit; split <;> decide
    rw [Nat.mod_eq_of_lt (by omega),sum_range_succ']
    simp [bit,Nat.testBit_shiftRight,Nat.add_mul,Nat.add_comm]

def stripe (w j : ℕ) := ((w >>> j) &&& spaced 128) % 65535

def population (w : ℕ) :=
  stripe w 0 + stripe w 1 + stripe w 2 + stripe w 3 +
  stripe w 4 + stripe w 5 + stripe w 6 + stripe w 7 +
  stripe w 8 + stripe w 9 + stripe w 10 + stripe w 11 +
  stripe w 12 + stripe w 13 + stripe w 14 + stripe w 15

theorem population_ok (w : ℕ) :
    population w = ∑ i ∈ range (2^11), bit w i := by
  have group (n : ℕ) : (∑ i ∈ range (n*16), bit w i) =
      ∑ i ∈ range n, ∑ j ∈ range 16, bit w (i*16+j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ n]
  rw [show 2^11 = 128*16 by decide,group,sum_comm]
  have eq (j : ℕ) : ∑ i ∈ range 128, bit w (i*16+j) = stripe w j := by
    simp [stripe,column _ 128 le_rfl,bit,Nat.testBit_shiftRight,Nat.add_comm]
  simp only [eq]
  simp [population,sum_range_succ]

def fast (k w : ℕ) := population (w &&& weightMask 11 k)

theorem fast_ok (k w : ℕ) : fast k w = tally 11 k w := by
  rw [fast,population_ok,tally_mask]

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.fast_ok


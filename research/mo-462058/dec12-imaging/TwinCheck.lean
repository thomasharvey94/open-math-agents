import Decoder
import Delay

namespace OMA.S_mo_462058.Fold
open Finset

/-- Structural version of delay. Row recursion reduces directly in the kernel. -/
def rowDelay : ℕ → ℕ → ℤ
  | 0,_ => 2
  | r+1,i => ((r+2).choose (i+1) : ℤ) + ((r+2).choose i : ℤ) +
    (if i=0 then 0 else rowDelay r (i-1)) +
    (if i=r+1 then 0 else rowDelay r i)

theorem row_eq (r i : ℕ) (le : i ≤ r) : rowDelay r i = delay i (r-i) := by
  induction r generalizing i with
  | zero => simp [show i=0 by omega,rowDelay,delay]
  | succ r ih =>
    rw [rowDelay]
    by_cases z : i = 0
    · subst i
      simp [delay,ih 0 (by omega)]

    by_cases last : i = r+1
    · subst i
      simp [delay,ih r le_rfl]
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    have eq : r = x + (r-(x+1)) + 1 := by omega
    let y := r-(x+1)
    have endpt : r-x=y+1 := by unfold y; omega
    rw [if_neg (by omega),if_neg (by omega),show x.succ-1=x by omega,ih x (by omega),ih x.succ (by omega),
      show r+1-x.succ=y+1 by omega,endpt,delay,show x+y+3=r+2 by unfold y; omega]

/-- Check that any zero total on this shell either has all digits zero
or induces a residual that cannot be cancelled on the next shell. -/
def clearPair (n : ℕ) : ℕ → ℤ → ℤ → Bool → Bool
  | 0,t,u,clean => t != 0 || clean || clearShell (n+1) ((n+1)/2+1) u false
  | k+1,t,u,clean =>
    if room n (k+1) < |t| then true
    else ([-2,-1,0,1,2] : List ℤ).all fun d =>
      clearPair n k (t - coeff n k * d) (u - 2*((n.choose k : ℤ)*rowDelay n k*d)) (clean && d == 0)

theorem pair_sound (n k : ℕ) (d e : ℕ → ℤ)
    (small : ∀ i, -2 ≤ d i ∧ d i ≤ 2) (other : ∀ i, -2 ≤ e i ∧ e i ≤ 2)
    (t u : ℤ) (clean : Bool) (checked : clearPair n k t u clean = true)
    (sum : (∑ i ∈ range k, coeff n i * d i) = t)
    (next : 2*(∑ i ∈ range k, lag n i * d i) +
      (∑ i ∈ range ((n+1)/2+1), coeff (n+1) i * e i) = u) :
    clean = true ∧ ∀ i < k, d i = 0 := by
  induction k generalizing t u clean with
  | zero =>
    simp at sum next
    subst t
    simp [clearPair] at checked
    rcases checked with done|rest
    · exact ⟨done,fun i hi => by omega⟩
    · have bad := clear_sound (n+1) _ e other u false rest next
      simp at bad
  | succ k ih =>
    have ht := within_room n (k+1) d small
    rw [sum] at ht
    rw [clearPair,if_neg (not_lt.mpr ht),List.all_eq_true] at checked
    have member : d k ∈ ([-2,-1,0,1,2] : List ℤ) := by
      have := small k
      simp
      omega
    rw [sum_range_succ] at sum next
    have child := checked (d k) member
    have prod : (n.choose k : ℤ)*rowDelay n k = lag n k := by
      unfold lag
      by_cases yes : k ≤ n
      · rw [row_eq n k yes]
      · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    rw [prod] at child
    have ok := ih _ _ _ child (by omega) (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨ok.1.1,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact ok.2 i lt
    · exact eq.symm ▸ ok.1.2

def canDecodePair (n : ℕ) := clearPair n (n/2+1) 0 0 true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fourteen_pair : canDecodePair 14 = true := by
  decide +kernel

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.fourteen_pair

import Pascal

namespace OMA.S_mo_462058.Fold

/-- Number of paths with one detour. The two positive outgoing steps
leave a shortest path. Either incoming step leaves a shorter detour. -/
def delay : ℕ → ℕ → ℤ
  | 0, 0 => 2
  | 0, y+1 => ((y+2).choose 1 : ℤ) + 1 + delay 0 y
  | x+1, 0 => 1 + ((x+2).choose (x+1) : ℤ) + delay x 0
  | x+1, y+1 => ((x+y+3).choose (x+2) : ℤ) + ((x+y+3).choose (x+1) : ℤ)
    + delay x (y+1) + delay (x+1) y

theorem count_delay (x y : ℕ) : count (x+y+2) (x,y) = delay x y := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero =>
      rw [count_step,fan_eq,count_min 1 0,count_min 0 1]
      simp [delay]
    | succ y ih =>
      rw [Nat.zero_add,count_step,fan_eq]
      have a := count_min 1 (y+1)
      rw [show 1+(y+1)=y+2 by omega] at a
      have b := count_min 0 (y+2)
      rw [Nat.zero_add] at b ih
      rw [a,b]
      simp [delay,ih]
  | succ x ih =>
    induction y with
    | zero =>
      rw [Nat.add_zero,count_step,fan_eq]
      have a := count_min (x+2) 0
      rw [Nat.add_zero] at a
      rw [a,count_min (x+1) 1]
      simp [delay,ih 0]
    | succ y iy =>
      rw [count_step,fan_eq]
      have a := count_min (x+2) (y+1)
      have b := count_min (x+1) (y+2)
      rw [show x+2+(y+1) = x+y+3 by omega] at a
      rw [show x+1+(y+2) = x+y+3 by omega] at b
      have c := ih (y+1)
      rw [show x+(y+1)+2=x+y+3 by omega] at c
      rw [show x+1+y+2=x+y+3 by omega] at iy
      rw [show x+1+(y+1)+1=x+y+3 by omega]
      simp [delay,a,b,c,iy]

def lag (n i : ℕ) : ℤ := (n.choose i : ℤ)*delay i (n-i)

theorem lag_symm (n i : ℕ) (le : i ≤ n) : lag n (n-i) = lag n i := by
  unfold lag
  rw [Nat.choose_symm le,show n-(n-i)=i by omega,← count_delay,← count_delay,add_comm (n-i) i]
  exact congrArg _ (count_swap _ (i,n-i))

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.count_delay

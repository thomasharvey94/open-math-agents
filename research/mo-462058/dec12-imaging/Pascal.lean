import Travel

namespace OMA.S_mo_462058.Fold
open Finset

theorem count_short {v : Vertex} {m : ℕ} (lt : m < depth v) : count m v = 0 := by
  simp [count,no_walk _ lt]

theorem count_min (x y : ℕ) :
    count (x+y) (x,y) = ((x+y).choose x : ℤ) := by
  have ex (x y m : ℕ) (lt : m < x+1+y) : count m (x+1,y) = 0 := count_short lt
  have ey (x y m : ℕ) (lt : m < x+(y+1)) : count m (x,y+1) = 0 := count_short lt
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => simp [count,walkSums]
    | succ y ih =>
      rw [show 0+y.succ = (0+y)+1 from rfl,count_step,fan_eq,ex _ _ _ (by omega),
        ey _ _ _ (by omega)]
      simpa using ih
  | succ x ih =>
    induction y with
    | zero =>
      rw [Nat.add_zero,count_step,fan_eq,ex _ _ _ (by omega),ey _ _ _ (by omega)]
      simpa using ih 0
    | succ y iy =>
      change count (x+1+y+1) (x+1,y+1) = (((x+1+y+1).choose (x+1)) : ℤ)
      rw [count_step,fan_eq,ex _ _ _ (by omega),ey _ _ _ (by omega),Nat.choose_succ_succ']
      have prior := ih (y+1)
      rw [show x+(y+1)=x+1+y by omega] at prior
      simp [prior,iy]

private theorem pascal_sum (n : ℕ) (T : ℕ → ℤ) :
    (∑ i ∈ range (n+2), ((n+1).choose i : ℤ) * T i) =
      ∑ i ∈ range (n+1), (n.choose i : ℤ) * (T i + T (i+1)) := by
  have left : (∑ i ∈ range (n+1), (n.choose i : ℤ)*T i) =
      (∑ i ∈ range (n+1), (n.choose (i+1) : ℤ)*T (i+1)) + T 0 := by
    have h := sum_range_succ' (fun i => (n.choose i : ℤ) * T i) (n+1)
    rw [sum_range_succ] at h
    simpa using h
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,mul_add,sum_add_distrib,
    show (n+1).choose 0 = 1 by simp,Nat.cast_one,one_mul]
  rw [left]
  ring

/-- Propagate an arbitrary linear measurement from a diagonal shell to
the corner when all interior source terms vanish. -/
theorem triangle (p : ℕ → ℕ → ℤ) (n : ℕ)
    (step : ∀ x y, x+y<n → p x y = p (x+1) y + p x (y+1)) :
    p 0 0 = ∑ i ∈ range (n+1), (n.choose i : ℤ) * p i (n-i) := by
  suffices ∀ k x y : ℕ, x+y+k=n →
      p x y = ∑ i ∈ range (k+1), (k.choose i : ℤ) * p (x+i) (y+(k-i)) by
    simpa using this n 0 0 (by simp)
  intro k
  induction k with
  | zero => intro x y _; simp
  | succ k ih =>
    intro x y eq
    rw [step x y (by omega),ih (x+1) y (by omega),ih x (y+1) (by omega),← sum_add_distrib]
    rw [pascal_sum k (fun i => p (x+i) (y+(k+1-i)))]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [show x+1+i = x+(i+1) by omega,show y+1+(k-i) = y+(k+1-i) by omega,
      show k+1-(i+1) = k-i by omega]
    ring

end OMA.S_mo_462058.Fold

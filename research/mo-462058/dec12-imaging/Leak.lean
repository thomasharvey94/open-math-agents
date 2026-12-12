import Transfer

namespace OMA.S_mo_462058.Fold
open Finset

def residual (f g : Image) (n k : ℕ) := ballSum (2*n+2)
  (fun v => count k v * gain f g (2*n+2-k) v)

def sourceTerm (f g : Image) (n k : ℕ) (v : Vertex) :=
  count k v * ((profile g v - profile f v) * count (2*n+2-k) v)

variable {f g : Image} {n k : ℕ}
theorem residual_step (bound : k < 2*n+2) :
    residual f g n k = residual f g n (k+1) + ballSum (2*n+2) (sourceTerm f g n k) := by
  let r := 2*n+2-(k+1)
  have eq : 2*n+2-k=r+1 := by unfold r; omega
  have trans := ball_transfer (count k) (gain f g r) (2*n+2)
    (fun _ h => count_short (by omega)) (fun _ h => gain_short _ _ (by unfold r; omega))
  unfold residual sourceTerm
  simp only [eq,gain_step,mul_add,ball_add]
  rw [trans]
  simp only [count_step,r]

theorem residual_start (f g : Image) (n : ℕ) :
    residual f g n 0 = 2*(first g (2*(n+1)) (0,0)-first f (2*(n+1)) (0,0)) := by
  unfold residual
  rw [ball_one (i:=0) (by omega) (fun v hv => by rw [count_short (by omega),zero_mul])]
  simp [layer,show 2*(n+1)=2*n+2 by omega,gain_corner,show count 0 (0,0)=1 by simp [count,walkSums]]

variable (prior : ∀ v, depth v < n → profile f v = profile g v)
include prior

theorem residual_early (le : k ≤ n) : residual f g n 0 = residual f g n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (by omega),residual_step (k:=k) (by omega)]
    refine add_eq_left.mpr ?_
    apply ball_zero
    intro v _
    unfold sourceTerm
    by_cases small : depth v < n
    · rw [prior v small,sub_self,zero_mul,mul_zero]
    · rw [count_short (by omega : k < depth v),zero_mul]

theorem source_only (le : n ≤ k) (hi : k ≤ n+1) :
    ballSum (2*n+2) (sourceTerm f g n k) = layer k (sourceTerm f g n k) := by
  apply ball_one (by omega)
  intro v hv
  unfold sourceTerm
  rcases lt_or_gt_of_ne hv with lt|gt
  · by_cases small : depth v < n
    · rw [prior v small,sub_self,zero_mul,mul_zero]
    · rw [count_off k v (by omega),zero_mul]
  · rw [count_short gt,zero_mul]

theorem final_residual : residual f g n (n+2) = layer n (sourceTerm f g n n) := by
  unfold residual
  rw [show 2*n+2-(n+2)=n by omega]
  rw [ball_one (i:=n) (by omega) (fun v hv => by
    rcases lt_or_gt_of_ne hv with lt|gt
    · rw [gain_before prior (by omega),mul_zero]
    · rw [gain_short _ _ gt,mul_zero])]
  unfold layer sourceTerm
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have depth_eq : depth (i,n-i) = n := by simp only [depth]; omega
  have short : count n (i,n-i) = (n.choose i : ℤ) := by
    have h := count_min i (n-i)
    rw [show i+(n-i)=n by omega] at h
    exact h
  simp only
  rw [gain_at prior depth_eq,short,show 2*n+2-n=n+2 by omega]
  ring

/-- If profiles first differ at n, the next first moment tests exactly the
next shell plus the leakage from n. The factor two is the two orders of
the outward and inward pieces at the distinguished visit. -/
theorem next_formula :
    2*(first g (2*(n+1)) (0,0)-first f (2*(n+1)) (0,0)) =
    2*layer n (sourceTerm f g n n) + layer (n+1) (sourceTerm f g n (n+1)) := by
  rw [← residual_start,residual_early prior (k:=n) le_rfl,
      residual_step (k:=n) (by omega),residual_step (k:=n+1) (by omega),
      source_only prior (k:=n) (by omega) (by omega),
      source_only prior (k:=n+1) (by omega) (by omega),
      final_residual prior]
  ring

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.next_formula

import FoldOrder
import Pascal

namespace OMA.S_mo_462058.Fold
open Finset

theorem gain_short (f g : Image) {m : ℕ} {v : Vertex} (short : m < depth v) :
    gain f g m v = 0 := by
  simp [gain,first,no_walk _ short]

variable {f g : Image} {n : ℕ} (earlier : ∀ v, depth v < n → profile f v = profile g v)

include earlier

theorem gain_before {m : ℕ} {v : Vertex} (lt : m + depth v < 2*n) :
    gain f g m v = 0 := by
  induction m generalizing v with
  | zero =>
    by_cases eq : v=(0,0)
    · subst v
      have pos : depth (0,0) < n := by simp [depth] at lt ⊢; omega
      rw [gain_zero,earlier _ pos,sub_self]
    · simp [gain,first,walkSums,eq]
  | succ m ih =>
    by_cases short : m + 1 < depth v
    · exact gain_short f g short
    rw [gain_step,earlier v (by omega),sub_self,zero_mul,add_zero]
    have h : ∀ w ∈ neighbors v, gain f g m w = 0 := by
      intro w hw
      have := (adjacent_cost hw v).2.2
      exact ih (by omega)
    apply le_antisymm _ (fan_nonneg fun w hw => (h w hw).ge)
    have cmp : fan (gain f g m) v ≤ fan (fun _ => 0) v := by
      apply Multiset.sum_map_le_sum_map
      exact fun w hw => (h w (Multiset.mem_coe.mp hw)).le
    simpa [fan] using cmp

theorem gain_at {v : Vertex} (eq : depth v = n) :
    gain f g n v = (profile g v - profile f v) * (n.choose v.1 : ℤ) := by
  have cnt : count n v = (n.choose v.1 : ℤ) := by
    rw [← eq]
    exact count_min _ _
  cases n with
  | zero =>
    have ev : v = (0,0) := Prod.ext (by unfold depth at eq; dsimp; omega)
      (by unfold depth at eq; dsimp; omega)
    subst v
    simp [gain_zero]
  | succ n =>
    rw [gain_step,cnt]
    have hz (w : Vertex) : gain f g n w = 0 := by
      by_cases found : n < depth w
      · exact gain_short f g found
      · exact gain_before earlier (by omega)
    have van : gain f g n = fun _ => 0 := funext hz
    rw [van]
    simp [fan]

theorem gain_inside (x y : ℕ) (inside : x+y<n) :
    gain f g (2*n-(x+y)) (x,y) =
      gain f g (2*n-(x+1+y)) (x+1,y) + gain f g (2*n-(x+(y+1))) (x,y+1) := by
  let k := 2*n-(x+1+y)
  have left : gain f g k (x-1,y) = 0 := gain_before earlier (by
    simp only [depth,k]
    omega)
  have down : gain f g k (x,y-1) = 0 := gain_before earlier (by
    simp only [depth,k]
    omega)
  rw [show 2*n-(x+y) = k+1 by unfold k; omega,gain_step,earlier (x,y) inside,
    sub_self,zero_mul,add_zero,fan_eq,left,down,show 2*n-(x+(y+1))=k by unfold k; omega]
  simp [k]

/-- At the first shell on which the folded profiles differ, the exact
first-moment difference is a signed sum with squared binomial weights.
No restrictions are imposed on the exterior of the shell. -/
theorem shell_formula :
    2 * (first g (2*n) (0,0) - first f (2*n) (0,0)) =
      ∑ i ∈ range (n+1), (n.choose i : ℤ)^2 *
        (profile g (i,n-i) - profile f (i,n-i)) := by
  have eq := triangle (fun x y => gain f g (2*n-(x+y)) (x,y)) n (gain_inside earlier)
  simp only [zero_add,Nat.sub_zero,gain_corner] at eq
  rw [eq]
  apply sum_congr rfl
  intro i hi
  have small := mem_range.mp hi
  rw [show 2*n-(i+(n-i))=n by omega,gain_at earlier (v := (i,n-i)) (by
    simp only [depth]
    omega)]
  simp only
  ring

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.shell_formula

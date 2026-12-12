import FiniteProfile

/-! The radius-thirteen result is sharp if one uses lengths only through
twice the target radius. All specified points below lie on shell fourteen. -/

namespace OMA.S_mo_462058.Fold
open Finset

def single14 : Image := fun v => decide (v = (6,8))
def triple14 : Image := fun v => decide (v = (4,10) ∨ v = (5,9) ∨ v = (9,5))

theorem below14 (v : Vertex) (small : depth v < 14) :
    profile single14 v = profile triple14 v := by
  obtain ⟨x,y⟩ := v
  change x+y < 14 at small
  have z (a b : ℕ) (eq : a+b=14) : (x,y) ≠ (a,b) ∧ (y,x) ≠ (a,b) := by
    simp only [ne_eq,Prod.mk.injEq]
    omega
  simp [profile,weight,single14,triple14,(z 6 8 rfl).1,(z 6 8 rfl).2,
    (z 4 10 rfl).1,(z 4 10 rfl).2,(z 5 9 rfl).1,(z 5 9 rfl).2,
    (z 9 5 rfl).1,(z 9 5 rfl).2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem collision14 :
    (∀ n ≤ 14, first single14 (2*n) (0,0) = first triple14 (2*n) (0,0)) ∧
    profile single14 (6,8) ≠ profile triple14 (6,8) := by
  refine ⟨?_,by decide +kernel⟩
  intro n small
  have eq := shell_formula (f:=single14) (g:=triple14) (n:=n)
    (fun v hv => below14 v (hv.trans_le small))
  have check : (∑ i ∈ range (n+1), (n.choose i : ℤ)^2 *
       (profile triple14 (i,n-i) - profile single14 (i,n-i))) = 0 := by
    rcases lt_or_eq_of_le small with lt|rfl
    · apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [below14 (i,n-i) (by simp only [depth]; omega),sub_self,mul_zero]
    · decide +kernel
  omega

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.collision14

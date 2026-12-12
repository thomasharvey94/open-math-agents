import Leak
import Delay
import Decoder

namespace OMA.S_mo_462058.Fold
open Finset

def delta (f g : Image) (n i : ℕ) := profile g (i,n-i) - profile f (i,n-i)
def digit (f g : Image) (n : ℕ) := orbitDigit n (delta f g n)

theorem delta_symm (f g : Image) (n i : ℕ) (le : i ≤ n) :
    delta f g n (n-i) = delta f g n i := by
  simp only [delta,profile,Prod.swap_prod_mk,show n-(n-i)=i by omega]
  ring

theorem delta_mid (f g : Image) (n i : ℕ) (mid : 2*i=n) :
    2*(delta f g n i / 2) = delta f g n i := by
  simp only [delta,show n-i=i by omega,profile,Prod.swap_prod_mk]
  omega

theorem digit_bound (f g : Image) (n i : ℕ) :
    -2 ≤ digit f g n i ∧ digit f g n i ≤ 2 := by
  have cap (v : Vertex) (a : Image) : 0 ≤ profile a v ∧ profile a v ≤ 2 := by
    unfold profile weight
    cases a v <;> cases a v.swap <;> decide
  have lo := cap (i,n-i) f
  have hi := cap (i,n-i) g
  unfold digit orbitDigit delta
  split <;> omega

theorem offset_term (f g : Image) (n : ℕ) :
    layer n (sourceTerm f g n n) = 2 * ∑ i ∈ range (n/2+1), lag n i * digit f g n i := by
  unfold digit
  rw [← half_weighted n (lag n) (lag_symm n) _ (delta_symm f g n) (delta_mid f g n)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have a := count_min i (n-i)
  have b := count_delay i (n-i)
  rw [show i+(n-i)=n by omega] at a b
  simp only [sourceTerm,show 2*n+2-n=n+2 by omega,a,b,lag,delta]
  ring

theorem new_term (f g : Image) (n : ℕ) :
    layer (n+1) (sourceTerm f g n (n+1)) =
      2 * ∑ i ∈ range ((n+1)/2+1), coeff (n+1) i * digit f g (n+1) i := by
  unfold digit
  rw [← half_shell _ _ (delta_symm f g (n+1)) (delta_mid f g (n+1))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have a := count_min i (n+1-i)
  rw [show i+(n+1-i)=n+1 by omega] at a
  simp only [sourceTerm,show 2*n+2-(n+1)=n+1 by omega,a,coeff,delta]
  ring

variable {f g : Image} {n : ℕ} (prior : ∀ v, depth v < n → profile f v = profile g v)
include prior

theorem onset_equation :
    first g (2*n) (0,0) - first f (2*n) (0,0) =
    ∑ i ∈ range (n/2+1), coeff n i * digit f g n i := by
  unfold digit
  have eq := half_shell n (delta f g n) (delta_symm f g n) (delta_mid f g n)
  have trial := shell_formula prior
  unfold coeff delta at eq
  unfold coeff delta
  omega

theorem lag_equation :
    first g (2*(n+1)) (0,0)-first f (2*(n+1)) (0,0) =
    2*(∑ i ∈ range (n/2+1), lag n i * digit f g n i) +
      ∑ i ∈ range ((n+1)/2+1), coeff (n+1) i * digit f g (n+1) i := by
  have eq := next_formula prior
  rw [offset_term,new_term] at eq
  omega

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.lag_equation

import Decoder

namespace OMA.S_mo_462058.Fold
open Finset
variable {f g : Image}

theorem shell_by_check (n : ℕ) (success : canDecode n = true)
    (earlier : ∀ v, depth v < n → profile f v = profile g v)
    (observed : first f (2*n) (0,0) = first g (2*n) (0,0)) :
    ∀ v, depth v = n → profile f v = profile g v := by
  let c (i : ℕ) := profile g (i,n-i) - profile f (i,n-i)
  have sum : (∑ i ∈ range (n+1), coeff n i*c i) = 0 := by
    change (∑ i ∈ range (n+1), (n.choose i : ℤ)^2 *
      (profile g (i,n-i) - profile f (i,n-i))) = 0
    rw [← shell_formula earlier, observed, sub_self,mul_zero]
  have symmetric (i : ℕ) (le : i ≤ n) : c (n-i) = c i := by
    simp only [c,profile,Prod.swap_prod_mk,show n-(n-i)=i by omega]
    ring
  have diag (i : ℕ) (mid : 2*i=n) : 2*(c i/2) = c i := by
    simp only [c,show n-i=i by omega,profile,Prod.swap_prod_mk]
    omega
  have cap (v : Vertex) (a : Image) : 0 ≤ profile a v ∧ profile a v ≤ 2 := by
    unfold profile weight
    cases a v <;> cases a v.swap <;> decide
  have small (i : ℕ) : -2 ≤ orbitDigit n c i ∧ orbitDigit n c i ≤ 2 := by
    have low := cap (i,n-i) f
    have high := cap (i,n-i) g
    unfold orbitDigit c
    split <;> omega
  rw [half_shell n c symmetric diag] at sum
  have dec := (clear_sound n (n/2+1) (orbitDigit n c) small 0 true success (by omega)).2
  have left (i : ℕ) (le : i ≤ n/2) : c i = 0 := by
    have d := dec i (by omega)
    unfold orbitDigit at d
    split at d
    · have := diag i (by omega)
      omega
    · exact d
  intro v hv
  obtain ⟨x,y⟩ := v
  change x+y=n at hv
  have eq : c x = 0 := by
    by_cases l : x ≤ n/2
    · exact left x l
    rw [← symmetric x (by omega)]
    exact left _ (by omega)
  unfold c at eq
  rw [show n-x=y by omega] at eq
  exact (sub_eq_zero.mp eq).symm

/-- All folded profiles through radius thirteen are determined by the
first moments of the even walks through length twenty-six. -/
theorem first_thirteen (obs : ∀ n ≤ 13, first f (2*n) (0,0) = first g (2*n) (0,0)) :
    ∀ v, depth v ≤ 13 → profile f v = profile g v := by
  suffices ∀ n ≤ 13, ∀ v, depth v = n → profile f v = profile g v from
    fun v hv => this (depth v) hv v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro le
    apply shell_by_check n (small_shells n (List.mem_range.mpr (by omega))) _ (obs _ le)
    exact fun v hv => ih _ hv (by omega) v rfl

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.first_thirteen

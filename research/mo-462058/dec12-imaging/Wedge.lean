import Front
import Dominance

namespace OMA.S_mo_462058.Fold
open Finset
variable {f g : Image}

theorem shell_recover (n : ℕ)
    (earlier : ∀ v, depth v < n → profile f v = profile g v)
    (central : ∀ v, depth v = n → n < 3*min v.1 v.2 → profile f v = profile g v)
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
  have cap (v : Vertex) (a : Image) : 0 ≤ profile a v ∧ profile a v ≤ 2 := by
    unfold profile weight
    cases a v <;> cases a v.swap <;> decide
  have small (i : ℕ) (_ : i ≤ n/3) : -2 ≤ c i ∧ c i ≤ 2 := by
    have low := cap (i,n-i) f
    have := cap (i,n-i) g
    unfold c
    omega
  have middle (i : ℕ) (le : i ≤ n) (l : n/3 < i) (r : n/3 < n-i) : c i = 0 := by
    unfold c
    rw [central (i,n-i) (by simp only [depth]; omega) (by simp only; omega),sub_self]
  have left : ∀ i ≤ n/3, c i = 0 := by
    apply decode n (n/3) c (by omega) small
    by_cases zero : n = 0
    · rw [show n/3=n by omega]
      exact sum
    have eq := fold_sum n (n/3) c (by omega) symmetric middle
    omega
  intro v hv
  obtain ⟨x,y⟩ := v
  change x+y=n at hv
  have eq : c x = 0 := by
    by_cases h : x ≤ n/3
    · exact left x h
    by_cases h' : n-x ≤ n/3
    · rw [← symmetric x (by omega)]
      exact left _ h'
    exact middle x (by omega) (by omega) (by omega)
  unfold c at eq
  rw [show n-x = y by omega] at eq
  exact (sub_eq_zero.mp eq).symm

/-- The first moments recover *all* reflected pair counts if any unknown
profile differences are confined to the two outer wedges. In particular the
ambiguous shell of a hypothetical H3 counterexample must meet the central
band, where neither coordinate is at least twice the other. -/
theorem wedge_recover
    (central : ∀ v, depth v < 3*min v.1 v.2 → profile f v = profile g v)
    (observed : ∀ n, first f (2*n) (0,0) = first g (2*n) (0,0)) :
    ∀ v, profile f v = profile g v := by
  suffices ∀ n, ∀ v, depth v = n → profile f v = profile g v from fun v => this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact shell_recover n (fun v hv => ih _ hv v rfl)
      (fun v eq lt => central v (by omega)) (observed n)

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.wedge_recover
